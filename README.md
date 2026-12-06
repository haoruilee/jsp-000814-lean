# JSP-000814 (Erdős Problem #981) — Lean 4 Formalization

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **JSP-000814** ([Erdős Problem #981](https://www.erdosproblems.com/981)), establishing the asymptotic average over primes of **both** the first-passage balance threshold $f'_\varepsilon(p)$ (Tang and Zhang 2025, [`arXiv:2512.24631`](https://arxiv.org/abs/2512.24631), `[TaZh25]`) and the eventual balance threshold $f_\varepsilon(p)$ (Elliott 1969, *Indag. Math.* 31, 164–171, `[El69]`) for quadratic-character partial sums.

## Main Theorems

For $\varepsilon > 0$ and prime $p$, define the balance predicate
$$\mathrm{Erdos981Property}(\varepsilon, p, N) \;:\Longleftrightarrow\; \sum_{n \le N} \left(\frac{n}{p}\right) < \varepsilon N,$$
matching `FormalConjectures/ErdosProblems/981.lean` verbatim, together with:
- the **first-passage** threshold $f'_\varepsilon(p) = \inf \{ m \in \mathbb{N} \mid \mathrm{Erdos981Property}(\varepsilon, p, m) \}$ (`[TaZh25]`), and
- the **eventual** threshold $f_\varepsilon(p) = \inf \{ m \in \mathbb{N} \mid \forall N \ge m,\ \mathrm{Erdos981Property}(\varepsilon, p, N) \}$ (`[El69]`).

Both target statements from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/981.lean) are proved in `JSP000814/Main.lean` and re-exported in the `Erdos981` and `JSP000814` namespaces:

1. **`Erdos981.erdos_981.variants.first_time`** / **`JSP000814.erdos_981_first_time`** (Tang and Zhang `[TaZh25]`, Theorem 1.1):
   ```lean
   theorem erdos_981.variants.first_time (ε : ℝ) (hε : 0 < ε) :
       ∃ c > (0 : ℝ), Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, f' ε p) * log x / x) atTop (𝓝 c)
   ```
2. **`Erdos981.erdos_981`** / **`JSP000814.erdos_981`** (Elliott `[El69]`):
   ```lean
   theorem erdos_981 (ε : ℝ) (hε : 0 < ε) :
       ∃ c > (0 : ℝ), Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, f ε p) * log x / x) atTop (𝓝 c)
   ```

Both theorems depend only on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` trust extensions.

## Architecture & Reuse of `google-deepmind/formal-papers` (`PaperLib`)

| Module | Contents |
| --- | --- |
| `JSP000814/Defs.lean` | Definitions `Erdos981Property`, `f`, `f'`, `legendreSum`, `oddPrimesLe`; complete-period vanishing $\sum_{n=1}^p (n/p) = 0$; $p$-periodicity; finiteness and threshold characterizations (`lt_f'_iff`, `lt_f_iff`, `pred_f_bad`, `f'_le_f`). |
| `JSP000814/CharacterBounds.lean` | Analytic character-sum inputs built directly on [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib` & `TauCeti`): Prime Number Theorem normalization (`TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop`), fundamental-discriminant primitive real character realization (`TauCeti.Multiquadratic.fundamentalDiscriminantCharCast`), Möbius-sifted Pólya–Vinogradov bound $O(u^{11/20})$ over odd integers (`IsPrimitive.norm_sum_Ioc_le_polyaVinogradov` + `PaperLib.NumberTheory.ArithmeticFunction.DivisorAsymptotics`), unconditional Siegel–Walfisz cancellation over odd primes (`Nat.exists_abs_primeCountingMod_sub_logIntegral_le`), and uniform Burgess sub-quarter power saving above $x^{26/100}$ (`BurgessPrimeBound.exists_burgess_subquarter_power_saving`). |
| `JSP000814/FourthMoment.lean` | Square-product quadruple bound $\#\{(a,b,c,d)\in[1,\ell]^4 : abcd=\square\} \le C_{\mathrm{sq}}\ell^{23/10}$; fourth-moment expansion across Range A ($\ell \le (\log x)^3$, Siegel–Walfisz), Range B ($(\log x)^3 < \ell < x^{26/100}$, Pólya–Vinogradov over odd integers), and Range C ($\ell \ge x^{26/100}$, Burgess cutoff); dyadic grid reduction and the uniform tail theorem `exists_tail_f_small`. |
| `JSP000814/Main.lean` | Joint equidistribution of $(\mathrm{jacobiSym}\,q\,p)_{q \le L}$ over odd primes (`tendsto_primeSignVec_density`), asymptotic densities for level sets of $f'_\varepsilon$ and $f_\varepsilon$, truncated-expectation Cauchy convergence, bridge from `oddPrimesLe x` to `Nat.primesBelow ⌈x⌉₊`, and final proofs of `Erdos981.erdos_981.variants.first_time` and `Erdos981.erdos_981`. |

## Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`).
- Pinned dependencies in `lakefile.toml` and `lake-manifest.json`: `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

### Fast Build (with upstream prebuilt caches)
```bash
lake exe cache get
lake build
```
To bulk-unpack `PaperLib` `.olean` archives upfront as well, run `lake exe cache get --unpack-deps && lake build`. To build everything from source without prebuilt caches, run `lake build --no-cache`.

### Axiom, Linter & Semantic-Bridge Verification
```bash
lake exe axioms --root JSP000814
lake exe runLinter --no-build JSP000814.Main
lake exe module-system JSP000814.Main
lake env lean --trust=0 JSP000814.lean
lake env lean --trust=0 verification/SemanticBridge.lean
lake env lean --stdin <<'EOF'
import JSP000814
#check @Erdos981.erdos_981.variants.first_time
#check @Erdos981.erdos_981
#print axioms Erdos981.erdos_981.variants.first_time
#print axioms Erdos981.erdos_981
EOF
```

## License & Attribution
- **Mathematical solvers**: P. D. T. A. Elliott (`[El69]`, eventual range $f_\varepsilon(p)$) and Quanyu Tang & Hao Zhang (`[TaZh25]`, `arXiv:2512.24631`, first-passage range $f'_\varepsilon(p)$).
- **Lean 4 formalization**: `@haoruilee`, licensed under Apache-2.0 (`LICENSE`). Third-party dependency notices are recorded in `THIRD_PARTY.md`.
