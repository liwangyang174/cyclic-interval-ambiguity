"""Check the uncompressed Metamath subset used by axis.mm (Python 3, no packages).

Accepted features: global constants, global variables, $f/$e hypotheses, scopes,
uncompressed $p proofs and $a assertions. Unsupported features fail closed.
For an independently maintained full-language implementation, mmverify.py from
https://github.com/david-a-wheeler/mmverify.py can also check the same database.
"""
from dataclasses import dataclass
from pathlib import Path
import sys


@dataclass(frozen=True)
class Rule:
    frame: tuple
    conclusion: tuple


def require(condition, why):
    if not condition:
        raise ValueError(why)


def verify(source):
    words = iter(source.split())
    stream = []
    for word in words:
        if word == '$(':
            for word in words:
                if word == '$)':
                    break
            else:
                raise ValueError('unterminated comment')
        else:
            stream.append(word)
    words = iter(stream)
    variables, constants, declared = set(), set(), set()
    rules, frames, theorems = {}, [[]], []

    def until(stop):
        buffer = []
        for word in words:
            if word == stop:
                return tuple(buffer)
            require(not word.startswith('$'), 'unexpected keyword '+word)
            buffer.append(word)
        raise ValueError('unterminated statement')

    def check(proof, target, active):
        stack = []
        for label in proof:
            if label in active:
                stack.append(active[label][1])
                continue
            require(label in rules, 'unknown or inactive label '+label)
            rule = rules[label]
            start = len(stack) - len(rule.frame)
            require(start >= 0, 'stack underflow at '+label)
            arguments = stack[start:]
            del stack[start:]
            substitution = {}

            def expand(tokens):
                return tuple(x for token in tokens for x in substitution.get(token,(token,)))

            for (kind, expr), argument in zip(rule.frame, arguments):
                if kind == '$f':
                    typ, variable = expr
                    require(bool(argument) and argument[0] == typ, 'wrong type at '+label)
                    substitution[variable] = argument[1:]
                else:
                    require(expand(expr) == argument, 'hypothesis mismatch at '+label)
            stack.append(expand(rule.conclusion))
        require(stack == [target], 'final stack differs from claimed conclusion')

    for label in words:
        if label == '${':
            frames.append([])
            continue
        if label == '$}':
            require(len(frames)>1, 'extra end of scope')
            frames.pop()
            continue
        if label in ('$c','$v'):
            require(len(frames)==1, 'only global declarations supported')
            names = until('$.')
            require(len(names)==len(set(names)) and not(set(names)&(variables|constants)), 'redeclared symbol')
            (constants if label == '$c' else variables).update(names)
            continue
        require(not label.startswith('$') and label not in declared, 'invalid or repeated label '+label)
        declared.add(label)
        kind = next(words, '')
        require(kind in ('$f','$e','$a','$p'), 'unsupported declaration '+kind)
        expression = until('$=' if kind == '$p' else '$.')
        require(expression and expression[0] in constants and set(expression)<=variables|constants, 'ill-formed expression')
        active = {l:(k,e) for frame in frames for l,k,e in frame}
        if kind == '$f':
            require(len(expression)==2 and expression[1] in variables,'invalid floating hypothesis')
            require(all(k!='$f' or e[1]!=expression[1] for k,e in active.values()), 'duplicate active type')
        if kind in ('$f','$e'):
            frames[-1].append((label,kind,expression))
            continue
        needed = set(expression)&variables
        for k,e in active.values():
            if k == '$e':
                needed.update(set(e)&variables)
        floats={e[1] for k,e in active.values() if k=='$f'}
        require(needed<=floats,'untyped variable in assertion frame')
        mandatory=tuple((k,e) for k,e in active.values() if k=='$e' or e[1] in needed)
        if kind=='$p':
            check(until('$.'),expression,active)
            theorems.append(label)
        rules[label]=Rule(mandatory,expression)
    require(len(frames)==1,'unclosed scope')
    return theorems


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('axis.mm')
    names = verify(path.read_text(encoding='ascii'))
    print('Verified '+str(len(names))+' theorems: '+', '.join(names))
