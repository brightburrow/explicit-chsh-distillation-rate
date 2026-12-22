# Explicit Dimension-Free Rates for CHSH One-Way Distillation and a Quantitative Universal Quadratic Capacity Criterion

**Author:** BrightBurrow Labs ([brightburrowlabs.com](https://brightburrowlabs.com) · `support@brightburrow.org`)

This repository contains the standalone manuscript, pure Lean 4 (`v4.33.1`, zero Mathlib) formal verification suite, and numerical audit script resolving **Goel's Open Question 9.2** (`doi:10.5281/zenodo.25451464`, explicit dimension-free CHSH one-way distillation rates without compactness or real quantifier elimination) and **Yu's quantitative Gaussian input problem** (`doi:10.5281/zenodo.25136214`, explicit support radius, photon energy, and coherent information lower bound).

## Main Results

1. **Theorem 1 (Explicit Quantitative Gaussian Input Theorem):** For every physical phase-insensitive one-mode Gaussian channel $\mathcal{G}_{\tau,y}$ with $|1-\tau|\le y<\tau$ and $\kappa := \min\{(\tau-y)/\tau, 1/2\}$, there exists a real $f\in C_c^1(0, R_*)$ with
   $$R_* \le \exp\!\left(\frac{300}{\kappa}\left(45 + \ln\frac{\tau}{\kappa}\right)\right)$$
   such that the rank-two reflected mixture $\rho = \frac{1}{2Z}(\lvert f_+\rangle\langle f_+\rvert + \lvert f_-\rangle\langle f_-\rvert)$ satisfies
   $$I_c(\rho, \mathcal{G}_{\tau,y}) \ge e^{-R_*^2}\ \text{nats}, \qquad \bar{n}(\rho) \le 18\,e^{R_*^2}.$$

2. **Theorem 2 (Quantitative Finite-Block Transfer):** Any violation $2g^2 - (a+b) = \gamma > 0$ of the universal quadratic criterion on block length $n$ with centered $\|Z\| \le B$ ($\mu := \gamma/B^2 \in (0, 1]$) yields an explicit blocklength $N_{\mathrm{blk}} \le 2n\,e^{125 R_\mu^2}$ and dimension-free quantum capacity floor
   $$Q(\mathcal{N}) \ge \frac{1}{6n}\exp(-126\,R_\mu^2)\ \text{bits}, \qquad R_\mu := \exp\!\left(\frac{600}{\mu}\left(46 + 2\ln\frac{1}{\mu}\right)\right).$$

3. **Theorem 3 (Explicit Dimension-Free CHSH Rates — Solving Open Question 9.2):** For every $\delta \in (0, 2\sqrt{2}-2]$ and $\Psi(\delta) := \frac{7500}{\delta}(51 + 2\ln(1/\delta))$:
   - Every finite-dimensional channel permitting CHSH score $\ge 2+\delta$ satisfies $Q(\mathcal{N}) \ge \exp(-\exp(\Psi(\delta)))$ bits.
   - Every finite-dimensional bipartite state $\omega_{AB}$ (arbitrary local dimensions) with $S(\omega)\ge 2+\delta$ satisfies
     $$\min\{D_\to(\omega), D_\leftarrow(\omega)\} \ge \exp\!\bigl(-\exp(\exp(\Psi(\delta)))\bigr)\ \text{ebits},$$
     bracketed above by the degradable amplitude-damping benchmark $\le (0.80348 + o(1))\delta$ (Proposition 4.1).

4. **Corollary 4 (Quantitative Depolarizing Capacity Floors):** Concrete dimensionless margins $\mu = \gamma/B^2$ for 1-use and 3-use qubit and qudit depolarizing witnesses (including Goel's $W_3$ witness at $p_0$ and BrightBurrow Labs' qudit $W_3$ witnesses at $c = 0.99115$, `doi:10.5281/zenodo.25512559`), each immediately yielding an explicit positive quantum capacity lower bound.

## Repository Contents

- `paper/main.tex`, `paper/refs.bib`, `paper/main.pdf` — Self-contained 17-page manuscript (compiles with 0 TeX warnings under `tectonic`).
- `lean/ExplicitCHSHBounds.lean` — Standalone pure Lean 4 (`v4.33.1`) verification of all 20 core algebraic, order, binomial, and inductive inequalities (zero Mathlib, zero `sorry`, zero `native_decide`, zero `set_option`).
- `scripts/verify_constants.py` — End-to-end numerical audit verifying every inequality, boundary case, single-pair expansion, error budget, amplitude-damping upper bound, and depolarizing margin (zero warnings under `python -W error`).
- `verify.sh` — One-command full verification harness (Lean 4 kernel check + `#print axioms` audit + forbidden-token audit + Python numerical audit + SHA-256 checksum verification).
- `SHA256SUMS.txt` — Cryptographic digests of all release artifacts.

## Reproducing All Checks

```bash
./verify.sh
```

Requirements:
- Lean 4 `v4.33.1` via `elan` (`leanprover/lean4:v4.33.1`) — zero Mathlib required.
- Python 3.10+ with `numpy` and `scipy` (pass `PYTHON=/path/to/python ./verify.sh` if using a virtualenv).
- Optional: `tectonic` to recompile `paper/main.tex`.

## Citation

See `CITATION.cff` or cite:

> BrightBurrow Labs (2026). *Explicit Dimension-Free Rates for CHSH One-Way Distillation and a Quantitative Universal Quadratic Capacity Criterion*. https://brightburrowlabs.com

## License

MIT License (see `LICENSE`).
