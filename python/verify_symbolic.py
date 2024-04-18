"""
Check the algebra of the proof for completely general tangent vectors.
"""

import sympy as sp
from flux import bordered, gram, normal

def check(n):
    v = sp.Matrix(sp.symbols(f"v1:{n + 1}"))
    T = [sp.Matrix(sp.symbols(f"t{j}_1:{n + 1}")) for j in range(1, n)]
    N = normal(T)
    assert sp.expand(v.dot(N) - bordered(v, T).det()) == 0, "v . N = det[v | T]"
    assert all(sp.expand(t.dot(N)) == 0 for t in T), "t_j . N = 0"
    assert sp.expand(N.dot(N) - gram(T).det()) == 0, "|N|^2 = det G"
    print(f"n = {n}:  v.N = det[v|T],  t_j.N = 0,  |N|^2 = det G")

if __name__ == "__main__":
    for n in (2, 3, 4):
        check(n)
    a, b = sp.Matrix(sp.symbols("a1:4")), sp.Matrix(sp.symbols("b1:4"))
    assert sp.expand(normal([a, b]) - a.cross(b)) == sp.zeros(3, 1)
    print("n = 3:  N is the cross product")
