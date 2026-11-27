"""Unbounded symbolic certificate for rotations of cyclic block subtractions.

Run with Python 3.10+ and no external packages. The kernel is the rules from
`Statement` through `same_translation`. The lower part constructs proofs.
The algebraic interpretation and trusted interface are described in the report.
"""

from collections import defaultdict
from dataclasses import dataclass


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Sum(tuple):
    """Canonical finite integer linear combination. Atom types depend on sort."""

    def __new__(cls, pairs=()):
        result = defaultdict(int)
        for key, count in pairs:
            result[key] += count
        return super().__new__(cls, sorted((k, v) for k, v in result.items() if v))

    def __add__(self, other):
        require(type(self) is type(other), 'sum sort')
        return type(self)(list(self) + list(other))

    def scale(self, number):
        require(type(number) is int, 'integer coefficient')
        return type(self)((k, number * v) for k, v in self)

    def __sub__(self, other):
        return self + other.scale(-1)


class Index(Sum):
    """Terms in an arbitrary additive abelian index group."""


def index(name):
    return Index([(name, 1)])


class Exponent(Sum):
    """Exponent vector of a monomial."""


class Scalar(Sum):
    """Integer polynomials, Laurent in character values only."""

    def __mul__(self, other):
        require(type(other) is Scalar, 'scalar product sort')
        return Scalar((m + n, a * b) for m, a in self for n, b in other)

    def star(self):
        def conjugate(monomial):
            new = []
            for (kind, name), power in monomial:
                if kind == 'phase':
                    new.append(((kind, name), -power))
                else:
                    require(kind in ('moment', 'conj'), 'scalar atom')
                    new.append((('conj' if kind == 'moment' else 'moment', name), power))
            return Exponent(new)
        return Scalar((conjugate(m), coefficient) for m, coefficient in self)


ONE = Scalar([(Exponent(), 1)])
ZERO = Scalar()


def phase(t):
    require(type(t) is Index, 'character argument')
    return Scalar([(Exponent([(('phase', name), power) for name, power in t]), 1)])


def moment(name):
    return Scalar([(Exponent([(('moment', name), 1)]), 1)])


class Vector(Sum):
    """An integral linear combination of formal translates of named vectors."""

    def rotate(self, t):
        return Vector(((name, p + t), count) for (name, p), count in self)

    def fourier(self):
        result = ZERO
        for (name, p), count in self:
            result += (phase(p) * moment(name)).scale(count)
        return result


def vector(name, t=Index()):
    return Vector([((name, t), 1)])


@dataclass(frozen=True)
class Statement:
    """A typed term equal or unequal to additive zero."""
    relation: str
    sort: type
    term: object


def claim(relation, term):
    require(type(term) in (Scalar, Index, Vector), 'term sort')
    if relation == 'trivial rotation stabilizer':
        require(type(term) is Vector, 'aperiodicity requires a vector')
    else:
        require(relation in ('=', '!='), 'relation')
    return Statement(relation, type(term), term)


@dataclass(frozen=True)
class Proof:
    conclusion: Statement
    premises: frozenset


def assumption(relation, term):
    s = claim(relation, term)
    return Proof(s, frozenset([s]))


def conclude(relation, term, *parents):
    return Proof(claim(relation, term), frozenset().union(*(p.premises for p in parents)))


def need(proof, relation, sort):
    require(proof.conclusion.relation == relation and proof.conclusion.sort is sort, 'judgment sort')
    return proof.conclusion.term


def ring(target, *weighted_equations):
    """Polynomial ideal membership with explicit multipliers."""
    require(type(target) is Scalar, 'polynomial target sort')
    total = ZERO
    for multiplier, equation in weighted_equations:
        require(type(multiplier) is Scalar, 'polynomial multiplier sort')
        total += multiplier * need(equation, '=', Scalar)
    require(total == target, 'polynomial certificate')
    return conclude('=', target, *(eq for _, eq in weighted_equations))


def linear(target, *weighted_equations):
    require(type(target) in (Index, Vector), 'linear sort')
    total = type(target)()
    for multiplier, equation in weighted_equations:
        total += need(equation, '=', type(target)).scale(multiplier)
    require(total == target, 'linear certificate')
    return conclude('=', target, *(eq for _, eq in weighted_equations))


def star(proof):
    relation = proof.conclusion.relation
    term = need(proof, relation, Scalar)
    return conclude(relation, term.star(), proof)


def project(proof):
    return conclude('=', need(proof, '=', Vector).fourier(), proof)


def cancel(factor_nonzero, product_zero, remaining):
    factor = need(factor_nonzero, '!=', Scalar)
    require(need(product_zero, '=', Scalar) == factor * remaining, 'integral-domain cancellation')
    return conclude('=', remaining, factor_nonzero, product_zero)


def factor_nonzero(product_nonzero, factor, other):
    require(need(product_nonzero, '!=', Scalar) == factor * other, 'nonzero product')
    return conclude('!=', factor, product_nonzero)


def transport_nonzero(original, new, difference):
    old = need(original, '!=', Scalar)
    require(need(difference, '=', Scalar) == new - old, 'inequality transport')
    return conclude('!=', new, original, difference)


def character_rule(proof, a, b):
    """For an injective unit-circle character, phi(a)=phi(b) iff a=b."""
    group_diff = a - b
    scalar_diff = phase(a) - phase(b)
    if proof.conclusion.relation == '=':
        require(need(proof, '=', Scalar) == scalar_diff, 'injective character')
        return conclude('=', group_diff, proof)
    require(need(proof, '!=', Index) == group_diff, 'distinct character values')
    return conclude('!=', scalar_diff, proof)


def same_translation(group_equation, name, t, u):
    require(need(group_equation, '=', Index) == t - u, 'translation indices')
    return conclude('=', vector(name, t) - vector(name, u), group_equation)


def apply_aperiodicity(aperiodic, fixed, shift):
    obj = need(aperiodic, 'trivial rotation stabilizer', Vector)
    require(need(fixed, '=', Vector) == obj - obj.rotate(shift), 'period equality')
    return conclude('=', shift, aperiodic, fixed)


def by_contradiction(hypothesis, equality, inequality):
    """Discharge T=0 when it yields U=0 and U!=0."""
    require(hypothesis.relation == '=', 'discharged hypothesis')
    value = need(equality, '=', equality.conclusion.sort)
    require(need(inequality, '!=', equality.conclusion.sort) == value, 'contradiction')
    remaining = (equality.premises | inequality.premises) - {hypothesis}
    return Proof(claim('!=', hypothesis.term), remaining)


def audit(label, proof, expected, allowed):
    require(proof.conclusion == expected, label + ': wrong goal')
    require(proof.premises <= frozenset(p.conclusion for p in allowed), label + ': extra hypothesis')
    print('PASS', label)


# Explicit certificates start here.
generator = index('1')
z = phase(generator)
base = vector('a')
A = moment('a')


def check_fourier_change_of_variable():
    # Reindex t=r+s, (R_s a)(r+s)=a((r+s)-s). Translation is a
    # permutation, and the transformed summands are equal pointwise.
    r, s = index('generic-r'), index('generic-s')
    zero_idx = Index()
    inverse1 = ((r + s) - s) - r
    inverse2 = ((r - s) + s) - r
    audit('shift bijection / both inverse identities', linear(inverse1), claim('=', zero_idx), [])
    audit('shift bijection / reverse composition', linear(inverse2), claim('=', zero_idx), [])

    def value_at(position):
        return moment('a at ' + repr(position))

    lhs = phase(r + s) * value_at((r + s) - s)
    rhs = phase(s) * phase(r) * value_at(r)
    audit('Fourier reindexing / summand identity for all r,s', ring(lhs - rhs), claim('=', ZERO), [])


def check_geometric_induction():
    # Invariant (1-z) S_b = 1-u, for S_0=0,u_0=1 and
    # S_{b+1}=S_b+u_b, u_{b+1}=z*u_b. Natural number induction.
    def inv(S, u):
        return (ONE - z) * S - (ONE - u)

    S = moment('genericS')
    u = moment('genericU')
    hyp = assumption('=', inv(S, u))
    audit('geometric sum induction / base', ring(inv(ZERO, ONE)), claim('=', inv(ZERO, ONE)), [])
    step = ring(inv(S + u, z * u), (ONE, hyp))
    audit('geometric sum induction / universal step', step, claim('=', inv(S + u, z * u)), [hyp])


def window(name, b):
    W = moment(name)
    u = phase(b)
    # The geometric-sum invariant just checked is instantiated at this width.
    geometric = assumption('=', (ONE - z) * W - (ONE - u))
    # For n>1, 0<b<n, 0 differs from both 1 and b modulo n.
    nontrivial_generator = assumption('!=', Index() - generator)
    nontrivial_width = assumption('!=', Index() - b)
    z_ne = character_rule(nontrivial_generator, Index(), generator)
    u_ne = character_rule(nontrivial_width, Index(), b)
    product_ne = transport_nonzero(u_ne, (ONE - z) * W, geometric)
    W_ne = factor_nonzero(product_ne, W, ONE - z)
    h = phase(b - generator)
    symmetric = W - h * W.star()
    symmetry_product = ring((ONE - z) * symmetric, (ONE, geometric), (u, star(geometric)))
    symmetry = cancel(z_ne, symmetry_product, symmetric)
    allowed = [geometric, nontrivial_generator, nontrivial_width]
    audit(name + ' / nonzero', W_ne, claim('!=', W), allowed)
    audit(name + ' / conjugate phase', symmetry, claim('=', symmetric), allowed)
    return W_ne, symmetry, allowed


def collision(name, i, j, s):
    return assumption('=', (base - vector(name, i)) - (base - vector(name, j)).rotate(s))


def axis(name, b, i, j, s, W_ne, symmetry):
    W, x, y = moment(name), phase(i), phase(j)
    h = phase(b - generator)
    p, q = A - x * W, phase(s) * (A - y * W)
    observed = collision(name, i, j, s)
    scalar_collision = project(observed)
    require(need(scalar_collision, '=', Scalar) == p - q, 'rotated observation')
    different = assumption('!=', i - j)
    xy_ne = character_rule(different, i, j)
    target = A - A.star() * x * y * h
    # x*y (p*bar(p)-q*bar(q)) plus a multiple of the window symmetry.
    factored = ring((x - y) * W.star() * target,
                    (x * y * p.star(), scalar_collision),
                    (x * y * q, star(scalar_collision)),
                    ((x - y) * A.star() * x * y, symmetry))
    first = cancel(xy_ne, factored, W.star() * target)
    result = cancel(star(W_ne), first, target)
    return result, [observed, different]


def zero_moment_case(name, i, j, s, W_ne):
    observed = collision(name, i, j, s)
    zero = assumption('=', A)
    W = moment(name)
    difference = phase(i) - phase(s + j)
    prod = ring(W * difference, (ONE.scale(-1), project(observed)), (ONE - phase(s), zero))
    t_eq = character_rule(cancel(W_ne, prod, difference), i, s + j)
    template_eq = same_translation(t_eq, name, i, s + j)
    fixed = linear(base - base.rotate(s), (1, observed), (1, template_eq))
    return t_eq, fixed, [zero, observed]


def periodic_case(s):
    different = assumption('!=', Index() - s)
    fixed = assumption('=', base - base.rotate(s))
    result = cancel(character_rule(different, Index(), s), project(fixed), A)
    audit('nonidentity period implies zero moment', result, claim('=', A), [different, fixed])


def common_center(first, second, u, v, A_ne):
    # Each equation states A=conj(A) phase(center).
    diff = phase(u) - phase(v)
    product = ring(A.star() * diff, (ONE, second), (ONE.scale(-1), first))
    equal_phases = cancel(star(A_ne), product, diff)
    return character_rule(equal_phases, u, v)


def run():
    check_fourier_change_of_variable()
    check_geometric_induction()
    b, c = index('b'), index('c')
    i, j, k, l, s, t = [index(x) for x in ('i', 'j', 'k', 'l', 's', 't')]
    W_ne, sym, w_hyp = window('W_b', b)
    V_ne, sym2, v_hyp = window('W_c', c)
    ij = i + j + b - generator
    kl = k + l + c - generator
    f, f_hyp = axis('W_b', b, i, j, s, W_ne, sym)
    g, g_hyp = axis('W_c', c, k, l, t, V_ne, sym2)
    audit('nontrivial pair locates reflection axis', f, claim('=', A - A.star() * phase(ij)), w_hyp + f_hyp)
    A_ne = assumption('!=', A)
    centers = common_center(f, g, ij, kl, A_ne)
    allowed = w_hyp + v_hyp + f_hyp + g_hyp + [A_ne]
    audit('two widths have the same corrected center', centers, claim('=', ij - kl), allowed)
    g2, g2_hyp = axis('W_b', b, i, k, t, W_ne, sym)
    centers2 = common_center(f, g2, ij, i + k + b - generator, A_ne)
    no_triple = linear(j - k, (1, centers2))
    audit('same-width distinct partners coincide when moment is nonzero', no_triple,
          claim('=', j - k), w_hyp + f_hyp + g2_hyp + [A_ne])
    translation, stabilizer, zero_hyp = zero_moment_case('W_b', i, j, s, W_ne)
    audit('zero moment / indices translate together', translation, claim('=', i - (s + j)), w_hyp + zero_hyp)
    audit('zero moment / collision rotation fixes original vector', stabilizer,
          claim('=', base - base.rotate(s)), w_hyp + zero_hyp)
    periodic_case(s)
    aperiodic = assumption('trivial rotation stabilizer', base)
    zero_s = apply_aperiodicity(aperiodic, stabilizer, s)
    ij_equal = linear(i - j, (1, translation), (1, zero_s))
    different = assumption('!=', i - j)
    nonzero_under_aperiodicity = by_contradiction(claim('=', A), ij_equal, different)
    aper_hyp = w_hyp + [collision('W_b', i, j, s), different, aperiodic]
    audit('aperiodic nontrivial collision forces nonzero moment', nonzero_under_aperiodicity,
          claim('!=', A), aper_hyp)
    partners = common_center(f, g2, ij, i + k + b - generator, nonzero_under_aperiodicity)
    audit('aperiodic collision class has at most two distinct indices', partners, claim('=', j-k),
          aper_hyp + g2_hyp)
    aper_centers = common_center(f, g, ij, kl, nonzero_under_aperiodicity)
    audit('cross-width center under aperiodicity alone', aper_centers, claim('=', ij - kl),
          aper_hyp + v_hyp + g_hyp)


def negative_controls():
    # A missing conjugate and an invalid zero divisor must both be rejected.
    i = index('negative-control')
    tests = [lambda: ring(phase(i) - phase(Index() - i)),
             lambda: cancel(assumption('!=', A), ring(ZERO), ONE)]
    for test in tests:
        try:
            test()
        except ValueError:
            continue
        raise ValueError('invalid proof accepted')
    print('PASS two deliberately invalid certificates rejected')


if __name__ == '__main__':
    run()
    negative_controls()
