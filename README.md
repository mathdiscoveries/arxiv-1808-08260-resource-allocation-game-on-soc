# Connected Nash Equilibria Without Unimodal Limit Welfare: A Five-Player Resource Allocation Game on a Path

Pure-kernel Lean 4.35 + Mathlib formalization proving all **7 main theorems** (`C1`--`C7`) and **1 supporting proposition** (`C0`)---**8 of 8** compared declarations in `comparator.json`---unconditionally (zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the 8 Palomar Comparator `sorry` placeholders).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Formalized Results (`ResourceAllocGame`)

For every real endowment $B \ge 1$, the explicit 5-player path game $G_B$ on $1 - 2 - 3 - 4 - 5$ has endowments $(B, 1, 1, 1, B)$, common concave $C^1$ utility $u(x) = 2x - x^2/2$ on $[0, 1]$ ($x + 1/2$ for $x > 1$), and weights $w_{12} = 1$, $(w_{21}, w_{23}) = (3/5, 2/5)$, $(w_{32}, w_{34}) = (1/2, 1/2)$, $(w_{43}, w_{45}) = (8/15, 7/15)$, $w_{54} = 1$.

### Supporting Proposition (`C0`)

1. **`game_wellPosed_and_bestResponse_char` (C0)** — Utility properties of $u$, existence and uniqueness of the realized-vector maximizer $x^i(f) = \text{pessimisticMove } i\, f$, best-response characterization, exact uniform mover selection under Protocol P1 (`Fin 60`), and full-support probability law $\mu_{\mathrm{unif}}$.

### Main Theorems (`C1`--`C7`)

2. **`nashEquilibria_isPathConnected` (C1)** — The Nash-equilibrium set $\operatorname{NE}$ of $G_B$ is path-connected in the Euclidean topology (specializing the general connectedness geometry of Lee et al., Lemma 21, Theorem 22, and Corollary 24, to $G_B$).
3. **`two_equilibria_distinct_welfare` (C2)** — There exist Nash equilibria of $G_B$ realizing $A = (4/5, 1/5, 1/2, 1/2)$ and $B^* = (4/5, 1/5, 3/5, 2/5)$ with welfares $\operatorname{SW}(A) = 1831/400$ and $\operatorname{SW}(B^*) = 9/2$, differing by $31/400$ (proved in `ResourceAllocGame/Equilibria.lean` using the matched proposal profiles `profileAFull` and `profileBFull` as proof witnesses).
4. **`p1_reaches_both_equilibria` (C3)** — Under Protocol P1 (uniform mover among non-best-responding players) and any initial probability law $\mu$ on $\mathbb{R}^8$, $\mathbb{P}(\tau < \infty \land z(\tau) = A) \ge \mu(I_A)/4$ and $\mathbb{P}(\tau < \infty \land z(\tau) = B^*) \ge \mu(I_B)/3$, both positive for full-support $\mu$.
5. **`p1_uniform_explicit_bounds` (C4)** — Under $\mu_{\mathrm{unif}}$, exact formulas $\mu_{\mathrm{unif}}(I_A) = \frac{1}{16}(1 - \frac{1}{2B})(1 - \frac{4}{5B})$ and $\mu_{\mathrm{unif}}(I_B) = \frac{384}{15625}(1 - \frac{4}{5B})(1 - \frac{2}{5B})$, yielding explicit limit-welfare atom lower bounds ($1/640$ and $384/390625$ at uniform endowment $B = 1$).
6. **`p2_absorption_bounds` (C5)** — Under Protocol P2 (uniform mover among all five players) and any initial probability law $\mu$ on $\mathbb{R}^8$, $\mathbb{P}(\forall t \ge 3,\; z(t) = A) \ge \frac{2}{125}\mu(I_A)$ and $\mathbb{P}(\forall t \ge 2,\; z(t) = B^*) \ge \frac{2}{25}\mu(I_B)$.
7. **`limitWelfare_not_unimodal_and_two_peaks` (C6)** — Under either Protocol P1 or P2 with any full-support initial law $\mu$, any almost everywhere measurable random variable $W$ agreeing with $W_\infty$ where the limit exists has atoms at both $9/2$ and $1831/400$, fails Khinchin unimodality, and exhibits two separated peaks ($C_1 < C_2 < C_3$, $\nu(C_2) < \min\{\nu(C_1), \nu(C_3)\}$) in every sufficiently fine interval partition of $\mathbb{R}$.
8. **`p1_exact_law_on_L` (C7)** — On the third explicit open subset $L \subseteq F$, every Protocol P1 run stops in at most $4$ moves with exact terminal law $\{A: 3/8,\; B^*: 5/8\}$, and $\mu_{\mathrm{unif}}(L) = \frac{1}{2500}(1 - \frac{1}{2B})(1 - \frac{4}{5B})$.

## Prior Work and Antecedents

- **Wei-Chun Lee, Vasilis Livanos, Ruta Mehta, and Hari Sundaram**, *Resource Allocation Game on Social Networks: Best Response Dynamics and Convergence*, `arXiv:1808.08260v1` (2018): proves connectedness of the Nash-equilibrium set (Lemma 21, Theorem 22, and Corollary 24), proves convergence of sequential best-response dynamics under a fixed positive discretization increment $\eta > 0$ on proposals (Section 3.2, Lemma 12 and Theorem 14), and informally conjectures in Section 5 that observed unimodality of convergence-point welfare histograms is an outcome of the connectedness of the Nash-equilibrium set. This formalization works on continuous proposals in $\mathbb{R}^8$ without invoking that discretized convergence theorem and proves that the implication reading fails inside the paper's model class for pessimistic sequential best-response dynamics (without contradicting or analyzing the source's empirical $10 \times 10$ grid simulation).
- **Elliot Anshelevich and Martin Hoefer**, *Contribution Games in Networks*, `arXiv:1004.1854v4` (2011): neighboring bilateral network contribution games with minimum-effort interaction rules (Section 4) and best-response convergence (Section 7), focused on pairwise equilibria and price of anarchy rather than unilateral limit-welfare laws.
- **Ioannis Panageas and Georgios Piliouras**, *Average Case Performance of Replicator Dynamics in Potential Games via Computing Regions of Attraction*, `arXiv:1403.3885v6` (2016): neighboring attraction-region framework weighting competing equilibria by basin volume under uniform initialization, cited as conceptual context for our attraction-set lower bounds.

## Repository Layout and Verification

- `Challenge.lean` — Palomar challenge specification holding all definitions and all 8 compared theorem statements (with intentional `sorry` placeholders for Palomar Comparator).
- `Solution.lean` — Re-exports the proved library `ResourceAllocGame`.
- `ResourceAllocGame/Defs.lean` — Core definitions matching `Challenge.lean` byte-for-byte.
- `ResourceAllocGame/BestResponse.lean` — Properties of `util`, Lemma 1–2 unique best responses, uniform `Fin 60` selection, and C0.
- `ResourceAllocGame/Equilibria.lean` — Path-connectedness of `NE` (C1) and existence of Nash equilibria realizing `A`, `B*` with exact welfares via proof witnesses `profileAFull` and `profileBFull` (C2).
- `ResourceAllocGame/UniformMeasure.lean` — Exact Lebesgue product calculations for `uniformInitLaw B` on `F`, `I_A`, `I_B`, `L`, and full support.
- `ResourceAllocGame/Dynamics.lean` — Protocol P1 branching bounds (C3), uniform bounds (C4), Protocol P2 absorption invariance (C5), and 9-branch exact decision tree on `L` (C7).
- `ResourceAllocGame/Unimodality.lean` — Khinchin unimodality continuity lemma, two-atom refutation, and fine-partition two-peak histogram theorem (C6).
- `ResourceAllocGame/Sanity.lean` — 8 hypothesis-satisfiability witnesses covering all 8 compared theorems plus positive and negative tests covering all specification definitions.
- `ResourceAllocGame/Verify.lean` — `#print axioms` verification for 109 explicitly listed theorems and lemmas in `ResourceAllocGame` (including all 8 compared theorems).
- `comparator.json` — Palomar Comparator manifest listing all 8 compared theorems.

Build and check locally with Lean 4.35.0:
```bash
lake build ResourceAllocGame Solution ResourceAllocGame.Verify ResourceAllocGame.Sanity
```
Mechanical Palomar Comparator verification runs in the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
