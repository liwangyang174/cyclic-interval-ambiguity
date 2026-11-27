"""Exact symbolic certificate for the residual-reflection identity (Python 3).

Conventions: (R v)(t)=v(t-s), (F v)(t)=v(h-t). Define D_i=D and
D_j=F D, where D and a are arbitrary integer-valued functions. Check

    (R-1)(a-Fa) = P + R F P,     P = R(a-D_j) - (a-D_i).

As P=0 is the collision hypothesis, the identity proves the conclusion.
The program does no finite sampling. Its free integer linear combinations
of formal evaluations remain valid when the arguments are reduced modulo
any m. The two negative controls check that the certificate is sensitive
to the sign and to the order of the two operators.
"""

from collections import Counter
from typing import NamedTuple


class Index(NamedTuple):
    # Coefficients of the arbitrary index t, shift s, and axis parameter h.
    t: int
    s: int
    h: int

    def minus_shift(self):
        return Index(self.t, self.s - 1, self.h)

    def reflected(self):
        return Index(-self.t, -self.s, 1 - self.h)


def atom(name):
    return lambda point: Counter({(name, point): 1})


def linear(x, y, sign):
    def at(point):
        terms = x(point)
        terms.update({term: sign * coefficient for term, coefficient in y(point).items()})
        return Counter({term: coefficient for term, coefficient in terms.items() if coefficient})
    return at


def subtract(x, y):
    return linear(x, y, -1)


def add(x, y):
    return linear(x, y, 1)


def rotate(x):
    return lambda point: x(point.minus_shift())


def reflect(x):
    return lambda point: x(point.reflected())


def main():
    a = atom("a")
    di = atom("D")
    dj = reflect(di)
    collision = subtract(rotate(subtract(a, dj)), subtract(a, di))
    residual = subtract(a, reflect(a))
    target = subtract(rotate(residual), residual)
    point = Index(1, 0, 0)
    transported = rotate(reflect(collision))
    if target(point) != add(collision, transported)(point):
        raise ArithmeticError("The universal identity was rejected.")
    if target(point) == subtract(collision, transported)(point):
        raise ArithmeticError("The wrong sign was accepted.")
    if target(point) == add(collision, reflect(rotate(collision)))(point):
        raise ArithmeticError("The wrong operator order was accepted.")
    print("PASS  (R-1)(a-Fa) = P+RFP as a symbolic identity.")
    print("PASS  Negative controls reject the wrong sign and operator order.")
    for (name, argument), coefficient in sorted(target(point).items()):
        print(f"  {coefficient:+d} {name}({argument.t}*t {argument.s:+d}*s {argument.h:+d}*h)")


if __name__ == "__main__":
    main()
