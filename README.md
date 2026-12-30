# square-packing

**Three-phase law for the wasted area of packing unit squares into $[0, k - \delta]^2$.**

An integer-sided square $[0, k]^2$ can be tiled cleanly by $k^2$ unit squares with zero wasted area. As soon as the side length drops slightly below an integer—to $L = k - \delta$ with $k \in \mathbb{Z}_{\ge 2}$ and $0 < \delta \le \tfrac{1}{2}$—the integer grid breaks, and any packing of freely rotated, pairwise interior-disjoint unit squares must leave a minimum wasted area $W_2(k - \delta) := (k - \delta)^2 - N(k - \delta)$.

## Main Result

There exist explicit universal constants $c, C > 0$ (for instance $c = 1.3 \times 10^{-4}$ and $C = 45$ in the manuscript, and $c_{\mathrm{lb}} = 3.84 \times 10^{-9}$ and $C_{\mathrm{ub}} = 52$ in Lean 4) such that for every integer $k \ge 2$ and every $\delta \in (0, \tfrac{1}{2}]$,

$$
c \max\bigl(k^{3/8}, k^{6/11}\delta^{3/11}, k^{3/5}\delta^{2/5}\bigr) \le W_2(k - \delta) \le C \max\bigl(k^{3/8}, k^{6/11}\delta^{3/11}, k^{3/5}\delta^{2/5}\bigr).
$$

As the shortfall $\delta$ varies across $(0, \tfrac{1}{2}]$, the wasted area passes through three distinct power-law regimes separated by transitions at $\delta \asymp k^{-5/8}$ and $\delta \asymp k^{-3/7}$:

| Regime | Shortfall $\delta$ | Wasted area $W_2(k - \delta)$ | Geometric mechanism |
| :--- | :--- | :--- | :--- |
| **Phase I** | $(0, k^{-5/8}]$ | $\Theta(k^{3/8})$ | Grid breaking: even a tiny shortfall forces $\Omega(k^{3/8})$ wasted area. |
| **Phase II** | $[k^{-5/8}, k^{-3/7}]$ | $\Theta(k^{6/11}\delta^{3/11})$ | Intermediate band: border compression balances against lattice phase drift. |
| **Phase III** | $[k^{-3/7}, \tfrac{1}{2}]$ | $\Theta(k^{3/5}\delta^{2/5})$ | Macroscopic compression: two tilted border strips absorb the full shortfall $\delta$. |

### Explicit Constants (Manuscript and Lean 4)

Letting $s(n)$ be the minimum side length of a square holding $n$ unit squares and $c^*(k) := \max\{c \in \mathbb{Z}_{\ge 0} : s(k^2 - c) = k\}$ the standard deficiency, the limiting below-integer wasted area satisfies $D(k) := \lim_{\delta \to 0^+} W_2(k - \delta) = c^*(k) + 1$.

| Inequality | Domain | Manuscript (`paper/main.pdf`) | Lean 4 (`SquarePacking/`) |
| :--- | :--- | :--- | :--- |
| Three-phase two-sided bound | $k \ge 2,\ 0 < \delta \le \tfrac{1}{2}$ | $c = 1.3 \times 10^{-4},\ C = 45$ | `c_lb` $= 3.84 \times 10^{-9}$, `C_ub` $= 52$ |
| All-real upper bound $W_2(x) \le C_{3/5} x^{3/5}$ | all real $x \ge 1$ | $C_{3/5} = 16$ | `C_three_fifths` $= 15$ |
| Half-integer lower bound $W_2(k + \tfrac{1}{2}) \ge c_{\mathrm{half}} k^{3/5}$ | all integers $k \ge 1$ | $c_{\mathrm{half}} = 6 \times 10^{-4}$ | `c_half` $= 9.3 \times 10^{-9}$ |
| Below-integer limit $D(k) = c^*(k) + 1 \ge c_1 k^{3/8}$ | all integers $k \ge 2$ | $c_1 = 7 \times 10^{-4}$ ($c^*(k) \ge 3.5 \times 10^{-4} k^{3/8}$ via $s(k^2-1)=k$) | `c_phase1` $= 2.76 \times 10^{-7}$ (`standardDeficiency_*`) |

## Key Ideas of the Proof

- **Upper bound (bent-cut border strips):** Retain an axis-aligned core $[0, k - b]^2$ with zero waste and absorb $\delta$ in two thin tilted border strips of width $b - \delta$. Packing each strip's end-trapezoids with recursive chains of bent-cut blocks and choosing the strip width $b$ and block slope $T$ yields all three regimes.
- **Lower bound (characteristic-flow phase tracking):** Extend the packing periodically outside $[0, L]^2$ and follow square alignment inward along smooth flow lines driven by the local tilt, quantifying how many squares drift out of phase with the exterior grid.
- **Lower bound (disjoint level-set localization):** Slice a single smoothed tilt field into pairwise disjoint dyadic level bands so that every angular scale draws from one shared $O(W_2)$ total-variation budget.

## Repository Contents

- [`paper/main.pdf`](paper/main.pdf) — Full manuscript ([`main.tex`](paper/main.tex)), with explicit constants derived in Section 3 and Appendix A
- [`SquarePacking/`](SquarePacking/) — Lean 4 formalization of the main theorem ([`SquarePacking/Main.lean`](SquarePacking/Main.lean)), the all-real-$x \ge 1$ upper bound (`explicit_three_fifths_ub_all_real`, `minWastedArea_three_fifths_ub_all_real`), the uniform half-integer $k^{3/5}$ lower bound (`minWastedArea_half_int_three_fifths_lb`), and the `standardDeficiency` bridge
- [`SquarePacking/Axioms.lean`](SquarePacking/Axioms.lean) — Machine-checked `#print axioms` verification for all exported headline theorems
- [`.github/workflows/lean.yml`](.github/workflows/lean.yml) — GitHub Actions CI workflow running `lake build --wfail SquarePacking SquarePacking.Axioms`
- [`CITATION.cff`](CITATION.cff) — Citation metadata

## Building the Formalization

```bash
lake build --wfail SquarePacking SquarePacking.Axioms
```

## Background

This problem originates with Erdős and Graham (1975) and Roth and Vaughan (1978), with subsequent advances by Chung and Graham (2020), Bui (2025/2026), McClenagan (2026), Ryu (2026), Gerko (2026), and Karakuş (2026)—who proposed the three-phase profile above and determined the sharp leading constant in the regime $\delta k^{3/7} \to \infty$. Full references and historical context appear in Section 1 of the paper.

## Acknowledgments

The proof strategy was developed in discussion with Gemini, and the Lean 4 formalization was carried out with Gemini.

## License

Manuscript and documentation: [CC-BY-4.0](LICENSE). Lean 4 code: [MIT](LICENSE).
