# Pre-Submission `lean-verify` Report — JSP-000814 (Erdős Problem #981)

## Verdict

**Verification passed.**

At proof commit **`07fe69184e578dd34708b0a401f968349eb13534`** (`https://github.com/haoruilee/jsp-000814-lean`, branch `main`), the Lean 4 (`v4.36.0`) formalization fully proves **both** standard formulations of **JSP-000814** ([Erdős Problem #981](https://www.erdosproblems.com/981)):
1. **First-passage balance range** (`Erdos981.erdos_981.variants.first_time` / `JSP000814.erdos_981_first_time`, Tang and Zhang 2025, [`arXiv:2512.24631`](https://arxiv.org/abs/2512.24631), `[TaZh25]`), and
2. **Eventual balance range** (`Erdos981.erdos_981` / `JSP000814.erdos_981`, Elliott 1969, *Indag. Math.* 31, 164–171, `[El69]`).

All modules build cleanly without modification (`lake exe cache get && lake build`), pass `--trust=0` elaboration/import checking, pass `lake exe axioms --root JSP000814` (280 local declarations and 11,594 dependency modules audited with 0 duplicate declarations and 0 megatheorems), pass `lake exe runLinter --no-build JSP000814.Main` and `lake exe module-system JSP000814.Main`, pass the `skills/lean-verify/scripts/audit.py` target-scoped check from `TheJustinSunPrize/awards` (`f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`), pass the standalone classical statement bridge `verification/SemanticBridge.lean`, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `07fe69184e578dd34708b0a401f968349eb13534` update only `README.md` and `verification/` documentation/bridge checks; every proof file `JSP000814.lean` and `JSP000814/*.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remain bit-for-bit identical to proof commit `07fe69184e578dd34708b0a401f968349eb13534`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000814` asks: *"For quadratic-character partial sums, what is the average initial range needed to reach the specified relative balance, over primes?"* and cites both `[El69]` (eventual balance threshold $f_\varepsilon(p)$) and `[TaZh25]` (first-passage balance threshold $f'_\varepsilon(p)$).
   - `Erdos981.Erdos981Property`, `Erdos981.f`, `Erdos981.f'`, `Erdos981.erdos_981`, and `Erdos981.erdos_981.variants.first_time` in `JSP000814/Main.lean` match `FormalConjectures/ErdosProblems/981.lean` (`google-deepmind/formal-conjectures` commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`) definitionally (`rfl`), quantifying over all $\varepsilon > 0$ (`(ε : ℝ) (hε : 0 < ε)`) and establishing `∃ c > (0 : ℝ), Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, ...) * log x / x) atTop (𝓝 c)`.
   - In addition, `verification/SemanticBridge.lean` (`lake env lean --trust=0 verification/SemanticBridge.lean`, exit code 0) machine-checks without modifying any proof file that Commit `07fe69184e578dd34708b0a401f968349eb13534`'s `Erdos981.erdos_981.variants.first_time` and `Erdos981.erdos_981` also imply—with the exact same positive constants $c > 0$—the classical odd-prime $p \le x$ formulations (`tang_zhang_classical_odd_primes_le` and `elliott_classical_odd_primes_le`) stated directly with Mathlib's `legendreSym p n` and explicit `1 ≤ ℓ` / `1 ≤ m` bounds as written in `[TaZh25]` Theorem 1.1 and `[El69]` Conjecture 1.1.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `07fe69184e578dd34708b0a401f968349eb13534`.
   - `lake exe cache get && lake build` succeeded across all 19,200 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 JSP000814.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` exited with code 0.
   - `lake exe axioms --root JSP000814` audited all 5 local modules (280 declarations) and 11,594 dependency modules with 0 duplicate declarations, 0 megatheorems, and `axioms-used: ["propext","Classical.choice","Quot.sound"]`.
   - `lake exe runLinter --no-build JSP000814.Main` and `lake exe module-system JSP000814.Main` exited with code 0.
   - `skills/lean-verify/scripts/audit.py` (`TheJustinSunPrize/awards` commit `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e`) verified all four exported target declarations (`Erdos981.erdos_981.variants.first_time`, `Erdos981.erdos_981`, `JSP000814.erdos_981_first_time`, `JSP000814.erdos_981`) with `status = "standard_axioms_only"` and zero issues.
3. **Does it fully solve the original problem?** **Yes.**
   - All positive $\varepsilon \in \mathbb{R}$ are covered (`0 < ε ≤ 1` via three-regime fourth-moment + dyadic grid + finite prime-character equidistribution; `ε > 1` via $f_\varepsilon(p) = f'_\varepsilon(p) = 1$ for every odd prime $p$).
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000814` (`problems/catalog-0801-0900.md`), `[El69]`, `[TaZh25]` (`arXiv:2512.24631`), and `google-deepmind/formal-conjectures` (`e1528c85e79cbeb98f16943eeef9079c068c79e7`).
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `JSP000814/Main.lean`, standalone definitional statement-replay check, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external checker note**: `lake env lean --trust=0 JSP000814.lean` passed (exit code 0). Note on `leanchecker`: in `leanprover/lean4:v4.36.0`, invoking `leanchecker` directly on downstream `module`-system `.olean` files crashes with signal 11 (exit 139), a toolchain binary limitation on `module` headers rather than a proof error; transitive axiom inspection (`#print axioms`) and `--trust=0` elaboration both pass cleanly.
- **Cache provenance**: Upstream `.olean` caches for `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) were hydrated from Google DeepMind's official `FormalPapers/scripts/fetch_lake_cache.sh` release artifacts, and all `JSP000814.*` modules were compiled from clean source.

## Target & File Hashes (Commit `07fe69184e578dd34708b0a401f968349eb13534`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `35767e78563f6e9a5188505f55497f1ad27fa330e87e42555aae38d8250c1a29`
- `lake-manifest.json`: `aef28f2cd3f5930e3c6368a8a2d7828d5133ead0f6aec811aff7e85d22375709`
- `JSP000814/Main.lean`: `94d59233b407659e83d5a0be021073100dfd9c6be50eefb434348a86d299574f`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos981.erdos_981.variants.first_time` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos981.erdos_981` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000814.erdos_981_first_time` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000814.erdos_981` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
