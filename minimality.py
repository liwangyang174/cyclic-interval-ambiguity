"""Make or check path certificates for the first asymmetric interval collision.

Each edge v -> k encodes the required equality a[k] - a[v] = weight.
The checker uses only integer sums along supplied paths.  It does not use
the classification formula, solve a linear system, or bound the entries.
"""
import argparse
import itertools
import json
from collections import Counter, deque
from pathlib import Path


def require(value, message):
    if not value:
        raise ValueError(message)


def cases():
    for n in range(2, 6):
        for b in range(1, n):
            for i, j in itertools.combinations(range(n), 2):
                for s in range(n):
                    yield n, b, i, j, s


def edges(case):
    n, b, i, j, s = case
    return [((k-s) % n, k, int((k-i) % n < b) - int((k-s-j) % n < b))
            for k in range(n)]


def reversed_path(path):
    return [-x for x in reversed(path)]


def generate(case):
    n = case[0]
    adj = [[] for _ in range(n)]
    for label, (u, v, w) in enumerate(edges(case), 1):
        adj[u].append((v, w, label))
        adj[v].append((u, -w, -label))
    paths, roots, values = {}, {}, {}
    for root in range(n):
        if root in roots:
            continue
        roots[root], paths[root], values[root] = root, [], 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v, w, label in adj[u]:
                total = values[u] + w
                if v not in roots:
                    roots[v], values[v] = root, total
                    paths[v] = paths[u] + [label]
                    queue.append(v)
                elif total != values[v]:
                    return dict(kind="inconsistent", start=root,
                                path=paths[u]+[label]+reversed_path(paths[v]))
    candidates = [("rotation", t) for t in range(1, n)]
    candidates += [("reflection", h) for h in range(n)]
    for kind, p in candidates:
        dst = [(p-k if kind == "reflection" else k-p) % n for k in range(n)]
        if all(roots[k] == roots[v] and values[k] == values[v] for k, v in enumerate(dst)):
            return dict(kind=kind, parameter=p,
                        paths=[reversed_path(paths[k])+paths[v] for k, v in enumerate(dst)])
    raise ValueError(("no certificate", case))


def walk(edge_table, start, path):
    v, weight = start, 0
    for label in path:
        require(type(label) is int and 1 <= abs(label) <= len(edge_table), "edge label")
        tail, head, w = edge_table[abs(label)-1]
        if label < 0:
            tail, head, w = head, tail, -w
        require(v == tail, "broken path")
        v, weight = head, weight + w
    return v, weight


def verify(case, cert):
    n = case[0]
    edge_table = edges(case)
    kind = cert["kind"]
    if kind == "inconsistent":
        root = cert["start"]
        require(type(root) is int and 0 <= root < n, "starting vertex")
        end, total = walk(edge_table, root, cert["path"])
        require(end == root and total != 0, "cycle must sum to a contradiction")
        return
    require(kind in ("rotation", "reflection"), "unknown certificate")
    p = cert["parameter"]
    require(type(p) is int and int(kind == "rotation") <= p < n, "symmetry parameter")
    require(len(cert["paths"]) == n, "missing coordinate")
    for k, path in enumerate(cert["paths"]):
        dest = (p-k if kind == "reflection" else k-p) % n
        require(walk(edge_table, k, path) == (dest, 0), "equality not established")


def check_witness():
    a = (2, 1, 2, 2, 1, 1)
    child = lambda i: tuple(x - int((k-i) % 6 < 3) for k, x in enumerate(a))
    def rotate(x, s):
        return tuple(x[(k-s) % 6] for k in range(6))
    require(child(0) == rotate(child(2), 3), "length-six witness equality")
    require(all(a != rotate(a, s) for s in range(1, 6)), "period")
    require(all(any(a[k] != a[(h-k) % 6] for k in range(6)) for h in range(6)), "mirror")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--make", action="store_true", help="regenerate certificates before checking")
    args = p.parse_args()
    path = Path(__file__).with_name("minimality.json")
    if args.make:
        data = [dict(case=list(case), proof=generate(case)) for case in cases()]
        path.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    data = json.loads(path.read_text(encoding="utf-8"))
    expected = list(cases())
    require(len(data) == len(expected), "incomplete case list")
    stats = Counter()
    for case, entry in zip(expected, data):
        require(entry["case"] == list(case), "case mismatch")
        verify(case, entry["proof"])
        stats[entry["proof"]["kind"]] += 1
    check_witness()
    print(f"PASS {len(expected)} path certificates for n=2..5: {dict(sorted(stats.items()))}")
    print("PASS length-six example: positive entries, aperiodic, no reflection, two equal outputs up to rotation")


if __name__ == "__main__":
    main()
