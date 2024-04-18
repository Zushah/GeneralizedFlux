"""
Flux of a vector field through a parameterized surface in R^n.

Two ways to compute the same number:
- flux_det          integrates det[F | d_1 phi | ... | d_{n-1} phi]   (the formula being proved)
- flux_definition   integrates (F . n_hat) sqrt(det G)                (the definition)

For the definition, n_hat comes from a singular value decomposition instead of the generalized
cross product, so that comparing the two numbers is a real test of the formula.
"""

from itertools import product
import numpy as np
import sympy as sp

def bordered(v, tangents):
    return sp.Matrix.hstack(sp.Matrix(v), *[sp.Matrix(t) for t in tangents])

def normal(tangents):
    n = len(tangents) + 1
    return sp.Matrix([bordered(sp.eye(n).col(i), tangents).det() for i in range(n)])

def gram(tangents):
    J = sp.Matrix.hstack(*[sp.Matrix(t) for t in tangents])
    return J.T * J

class Surface:
    def __init__(self, name, x, F, u, phi, box, exact):
        self.name, self.u, self.box, self.exact = name, list(u), box, exact
        self.phi = sp.Matrix(phi)
        self.field = sp.Matrix(F).subs(dict(zip(x, phi)), simultaneous=True)
        self.tangents = [self.phi.diff(s) for s in self.u]
        self.integrand = sp.simplify(bordered(self.field, self.tangents).det())

    def flux_exact(self):
        result = self.integrand
        for s, (lo, hi) in zip(self.u, self.box):
            result = sp.integrate(sp.expand(result), (s, lo, hi))
        return sp.simplify(result)

    def _midpoints(self, m):
        axes, cell = [], 1.0
        for lo, hi in self.box:
            lo, hi = float(lo), float(hi)
            h = (hi - lo) / m
            axes.append(lo + h * (np.arange(m) + 0.5))
            cell *= h
        points = np.array(list(product(*axes)))
        return points, cell

    def _sample(self, points):
        J = sp.Matrix.hstack(*self.tangents)
        field = sp.lambdify(self.u, list(self.field), "numpy")
        jacobian = sp.lambdify(self.u, list(J), "numpy")
        columns = points.T
        fill = lambda values: np.stack([np.broadcast_to(np.asarray(v, float), len(points)) for v in values], axis=-1)
        return fill(field(*columns)), fill(jacobian(*columns)).reshape(-1, *J.shape)

    def flux_det(self, m):
        points, cell = self._midpoints(m)
        F, J = self._sample(points)
        return cell * np.linalg.det(np.concatenate([F[:, :, None], J], axis=2)).sum()

    def flux_definition(self, m):
        points, cell = self._midpoints(m)
        F, J = self._sample(points)
        n_hat = np.linalg.svd(J)[0][:, :, -1]
        side = np.sign(np.linalg.det(np.concatenate([n_hat[:, :, None], J], axis=2)))
        area = np.sqrt(np.linalg.det(np.swapaxes(J, 1, 2) @ J))
        return cell * (np.einsum("ij,ij->i", F, n_hat) * side * area).sum()

def examples():
    x, y, z, w = sp.symbols("x y z w", real=True)
    r, s, t = sp.symbols("r s t", real=True)
    pi, sin, cos = sp.pi, sp.sin, sp.cos
    return [
        Surface("circle in R^2, F = x", (x, y), (x, y), (t,), (cos(t), sin(t)), [(0, 2 * pi)], 2 * pi),
        Surface("sphere in R^3, F = x", (x, y, z), (x, y, z), (s, t), (sin(s) * cos(t), sin(s) * sin(t), cos(s)), [(0, pi), (0, 2 * pi)], 4 * pi),
        Surface("sphere in R^3, F = (x^3, y^3, z^3)", (x, y, z), (x**3, y**3, z**3), (s, t), (sin(s) * cos(t), sin(s) * sin(t), cos(s)), [(0, pi), (0, 2 * pi)], sp.Rational(12, 5) * pi),
        Surface("paraboloid in R^3, F = (y, x, 1 + z)", (x, y, z), (y, x, 1 + z), (r, t), (r * cos(t), r * sin(t), 1 - r**2), [(0, 1), (0, 2 * pi)], sp.Rational(3, 2) * pi),
        Surface("hypersphere in R^4, F = x", (x, y, z, w), (x, y, z, w), (r, s, t), (cos(r), sin(r) * cos(s), sin(r) * sin(s) * cos(t), sin(r) * sin(s) * sin(t)), [(0, pi), (0, pi), (0, 2 * pi)], 2 * pi**2),
    ]
