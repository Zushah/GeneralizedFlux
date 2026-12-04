# Generalized Flux

A proof of the formula for the flux of a vector field through a parameterized surface in $`\mathbb{R}^n`$.

## Mathematics

Let $`S`$ be parameterized by $`\varphi : U \subset \mathbb{R}^{n-1} \to \mathbb{R}^n`$, and let $`\mathbf{F}`$ be a vector field on $`\mathbb{R}^n`$. Then

```math
\int_S \mathbf{F} \cdot \hat{\mathbf{n}} \, dS = \int_U \det\big[ \mathbf{F}(\varphi(u)) \mid \partial_1\varphi \mid \cdots \mid \partial_{n-1}\varphi \big] \, du.
```

Here $`dS = \sqrt{\det(D\varphi^\mathsf{T} D\varphi)} \, du`$ is the area element, and $`\hat{\mathbf{n}}`$ is the unit normal for which $`\det[\hat{\mathbf{n}} \mid D\varphi]`$ is positive. For $`n = 3`$ this is the usual $`\mathbf{F} \cdot (\partial_1\varphi \times \partial_2\varphi)`$.

## Repository

1. `python --version` to confirm that [Python](https://www.python.org/) is installed, `lean --version` to confirm that [Lean](https://lean-lang.org/) is installed, `tectonic --version` to confirm that [Tectonic](https://tectonic-typesetting.github.io/) is installed, `make --version` to confirm that [Make](https://www.gnu.org/software/make/) is installed, and `git --version` to confirm that [Git](https://git-scm.com/) is installed.
2. `git clone https://github.com/Zushah/GeneralizedFlux.git` to download the code.
3. `cd GeneralizedFlux` to enter the repo folder.
4. `python -m venv .venv` to create a virtual environment.
5. `.venv/Scripts/Activate.ps1` (Windows) or `source .venv/bin/activate` (MacOS/Linux) to activate the virtual environment.
6. `python -m pip install -e .` to install Numpy and Sympy in the virtual environment.
7. `python python/verify_symbolic.py; python python/verify_numeric.py` (Windows) or `make python` (MacOS/Linux) to run the symbolic and numeric checks.
8. `tectonic latex/proof.tex` (Windows) or `make latex` (MacOS/Linux) to compile `./latex/proof.tex` into `./latex/proof.pdf`.
9. `cd lean; lake exe cache get; cd ..` (Windows) or `make lean-cache` (MacOS/Linux) to download a prebuilt Mathlib (a few gigabytes only needed once).
10. `cd lean; lake build; lake env lean ../scripts/axioms.lean; cd ..` (Windows) or `make lean` (MacOS/Linux) to check the Lean proof.
11. `make all` (MacOS/Linux) to run steps 7, 8, and 10 together after the first time.

## License

[Apache 2.0](https://github.com/Zushah/GeneralizedFlux/blob/main/LICENSE.md) © 2023-2026 [Zushah](https://github.com/Zushah).
