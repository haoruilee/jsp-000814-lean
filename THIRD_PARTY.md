# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000814**
(Erdős Problem #981: average first-passage and eventual balance thresholds for quadratic
character partial sums over primes).

## Upstream Lean Libraries (Imported via Lake)

1. **`google-deepmind/formal-papers` (`PaperLib`)**
   - URL: https://github.com/google-deepmind/formal-papers
   - Commit: `91adefe6461210c45db016e24d90cbff62062886`
   - License: Apache License 2.0 (Copyright 2026 Google LLC)
   - Modules imported as library dependencies:
     - `PaperLib.NumberTheory.LFunctions.BurgessPrimeBound` (Burgess prime character sum sub-quarter power saving)
     - `PaperLib.NumberTheory.Analytic.PolyaVinogradov` (Pólya–Vinogradov inequality)
     - `PaperLib.NumberTheory.Sieve.ProgressionAsymptotic` (unconditional Siegel–Walfisz theorem for primes in arithmetic progressions)
     - `PaperLib.NumberTheory.ArithmeticFunction.DivisorAsymptotics` (divisor-count power bounds)

2. **`TauCetiProject/TauCeti`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/TauCetiProject/TauCeti
   - Revision: `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`)
   - License: Apache License 2.0

3. **`leanprover-community/mathlib4`** (transitive dependency of `FormalPapers`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Revision: `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
   - License: Apache License 2.0

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/981.lean`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0 (Copyright 2026 The Formal Conjectures Authors)
  - Used as the reference specification for the formal statement shapes (`Erdos981Property`,
    `f'`, `f`, `erdos_981.variants.first_time`, and `erdos_981`).

## Mathematical Sources Credited

- **Quanyu Tang and Hao Zhang**, *Average first-passage times for character sums*,
  arXiv:2512.24631 (2025). Resolves the first-passage formulation
  $f'_\varepsilon(p) = \min\{\ell \ge 1 : S_\ell(p) < \varepsilon \ell\}$, proving
  $\sum_{p \le x} f'_\varepsilon(p) \sim c_\varepsilon \frac{x}{\log x}$ with $c_\varepsilon > 0$.
- **P. D. T. A. Elliott**, *A conjecture of Erdős concerning character sums*,
  Indag. Math. 31 (1969), 164–171. Resolves the eventual-threshold formulation
  $f_\varepsilon(p) = \min\{m \ge 1 : \forall N \ge m,\ S_N(p) < \varepsilon N\}$, proving
  $\sum_{p \le x} f_\varepsilon(p) \sim C_\varepsilon \frac{x}{\log x}$ with $C_\varepsilon > 0$.
