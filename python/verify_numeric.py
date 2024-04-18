"""
Compare the determinant formula with the definition of flux and with known exact values.
"""

import numpy as np
import sympy as sp
from flux import examples

CELLS = {1: 400, 2: 200, 3: 40}

if __name__ == "__main__":
    print(f"{'surface and field':<44}{'exact':>8}{'det formula':>14}{'definition':>14}")
    for surface in examples():
        assert sp.simplify(surface.flux_exact() - surface.exact) == 0, surface.name
        m = CELLS[len(surface.u)]
        by_formula, by_definition = surface.flux_det(m), surface.flux_definition(m)
        assert np.isclose(by_formula, by_definition, rtol=1e-9), surface.name
        assert np.isclose(by_formula, float(surface.exact), rtol=2e-3), surface.name
        print(f"{surface.name:<44}{str(surface.exact):>8}{by_formula:>14.6f}{by_definition:>14.6f}")
