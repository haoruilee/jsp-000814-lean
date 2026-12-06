/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000814.Defs
import all PaperLib.NumberTheory.LFunctions.BurgessPrimeBound
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import all PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import all PaperLib.NumberTheory.ArithmeticFunction.DivisorAsymptotics
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Analytic Number Theory Bridges from `PaperLib` and `TauCeti`

Connects Jacobi-symbol sums for JSP-000814 directly to the zero-custom-axiom theorems in
`google-deepmind/formal-papers` (`PaperLib`) and `TauCeti`:

1. `tendsto_oddPrimesLe_mul_log_div_atTop`: PNT asymptotic $\pi_{\mathrm{odd}}(x) \sim x / \log x$.
2. `exists_polyaVinogradov_odd_jacobiSym`: uniform Pólya–Vinogradov bound over odd integers
   for every non-square $u \ge 1$.
3. `exists_siegelWalfisz_oddPrime_jacobiSym`: uniform Siegel–Walfisz bound over odd primes
   for non-square $u \ge 1$ up to polylogarithmic height.
4. `exists_burgess_uniform_cutoff`: uniform Burgess sub-quarter cutoff showing
   $|S_\ell(p)| < (\varepsilon / 2) \ell$ for all $p \le x$ and $\ell \ge x^{26/100}$.
-/

@[expose] public section

open Finset Filter Real ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace JSP000814

/-! ### 1. Prime-counting asymptotic for `oddPrimesLe` -/

theorem oddPrimesLe_card_add_one {x : ℝ} (hx : 2 ≤ x) :
    (oddPrimesLe x).card + 1 = Nat.primeCounting ⌊x⌋₊ := by
  have hsplit : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      insert 2 (oddPrimesLe x) := by
    ext p
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨hI, hp⟩
      rcases hp.eq_two_or_odd' with rfl | hodd
      · exact Or.inl rfl
      · exact Or.inr ⟨hI, hp, hodd⟩
    · rintro (rfl | ⟨hI, hp, _⟩)
      · exact ⟨⟨by omega, Nat.le_floor hx⟩, Nat.prime_two⟩
      · exact ⟨hI, hp⟩
  have hnot2 : 2 ∉ oddPrimesLe x := by simp [oddPrimesLe]
  have hcnt : ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  rw [← hcnt, hsplit, Finset.card_insert_of_notMem hnot2]

/-- Prime Number Theorem normalisation `(oddPrimesLe x).card * log x / x → 1` as `x → ∞`. -/
theorem tendsto_oddPrimesLe_mul_log_div_atTop :
    Tendsto (fun x : ℝ => ((oddPrimesLe x).card : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  obtain ⟨c₃, hc₃_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, _, hpi_li⟩ := hsw 1 zero_lt_one
  have hpi_eq : ∀ x : ℝ, 2 ≤ x →
      Nat.primeCountingMod x 1 0 = Nat.primeCounting ⌊x⌋₊ := by
    intro x _
    rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.cast_one, Int.modEq_one, and_true]
  have herr : Tendsto (fun x : ℝ =>
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x) * Real.log x / x)
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun x : ℝ =>
        C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ => C * u ^ 2 * Real.exp (-c₃ * u)) atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop hc₃_pos tendsto_id)
        have h2 := h1.const_mul (C / c₃ ^ 2)
        rw [mul_zero] at h2
        refine h2.congr fun u => ?_
        dsimp only [Function.comp_def, id_eq]
        have hc0 : c₃ ≠ 0 := hc₃_pos.ne'
        field_simp
      have hcomp := hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      dsimp only [Function.comp_def]
      rw [Real.sq_sqrt (Real.log_nonneg hx1)]
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hx2 : (2 : ℝ) ≤ x := by linarith
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog1 : (1 : ℝ) ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have hbd := hpi_li x hx2 1 le_rfl (by simpa using hlog1) 0 (isCoprime_zero_left.mpr isUnit_one)
    rw [hpi_eq x hx2, Nat.totient_one, Nat.cast_one, div_one] at hbd
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.log x),
      abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    calc
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x| * Real.log x
        ≤ (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) * Real.log x :=
          mul_le_mul_of_nonneg_right hbd (by linarith)
      _ = C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x)) * x := by ring
  have hpi_tendsto : Tendsto (fun x : ℝ =>
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
    have hsum := hli.add herr
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    ring
  have h1_zero : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hsub := hpi_tendsto.sub h1_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
  have hcard : ((oddPrimesLe x).card : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ) - 1 := by
    have := oddPrimesLe_card_add_one hx2
    exact eq_sub_iff_add_eq.mpr (by exact_mod_cast this)
  rw [hcard]
  ring

theorem eventually_oddPrimesLe_ge_half_div_log :
    ∀ᶠ x : ℝ in atTop, x / (2 * Real.log x) ≤ ((oddPrimesLe x).card : ℝ) := by
  have h := (tendsto_order.mp tendsto_oddPrimesLe_mul_log_div_atTop).1 (1 / 2) (by norm_num)
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have := (lt_div_iff₀ hx_pos).mp hx
  linarith

/-! ### 2. Non-square decomposition and fundamental-discriminant character -/

theorem sq_mul_squarefree_of_not_isSquare {u : ℕ} (hu : 1 ≤ u) (hnsq : ¬ IsSquare u) :
    ∃ d₀ s : ℕ, 2 ≤ d₀ ∧ 1 ≤ s ∧ Squarefree d₀ ∧ s ^ 2 * d₀ = u := by
  obtain ⟨s, d₀, heq, hsf⟩ := exists_sq_mul_squarefree u
  have hs_pos : 1 ≤ s := by
    rcases eq_or_ne s 0 with rfl | _
    · simp at heq; omega
    · omega
  have hd_pos : 1 ≤ d₀ := by
    rcases eq_or_ne d₀ 0 with rfl | _
    · simp at heq; omega
    · omega
  have hd2 : 2 ≤ d₀ := by
    rcases eq_or_lt_of_le hd_pos with rfl | hgt
    · exfalso; apply hnsq; exact ⟨s, by rw [← heq]; ring⟩
    · exact hgt
  exact ⟨d₀, s, hd2, hs_pos, hsf, heq⟩

theorem jacobiSym_sq_left_eq_ite (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    jacobiSym ((s : ℤ) ^ 2) n = if Nat.Coprime s n then 1 else 0 := by
  rw [jacobiSym.pow_left]
  split_ifs with hcop
  · have h0 : jacobiSym (s : ℤ) n ≠ 0 := by
      rw [Ne, jacobiSym.eq_zero_iff]
      rintro ⟨_, hnot⟩
      exact hnot (by simpa [Int.gcd_natCast_natCast] using hcop)
    rcases jacobiSym.trichotomy (s : ℤ) n with h | h | h
    · exact absurd h h0
    · simp [h]
    · simp [h]
  · have hz : jacobiSym (s : ℤ) n = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨hn, by simpa [Int.gcd_natCast_natCast] using hcop⟩
    simp [hz]

/-- Evaluation of `fundamentalDiscriminantCharCast ℂ D hD` at odd naturals gives `jacobiSym d₀ n`. -/
private theorem fundamentalDiscriminantCharCast_odd_nat {d₀ : ℕ} (hd2 : 2 ≤ d₀) (hsf : Squarefree d₀) :
    let D : ℤ := TauCeti.Multiquadratic.fundamentalDiscriminant (d₀ : ℤ)
    have hD : Int.IsFundamentalDiscr D :=
      TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
        (Int.squarefree_natCast.mpr hsf)
    let χ : DirichletCharacter ℂ D.natAbs :=
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
    2 ≤ D.natAbs ∧ D.natAbs ≤ 4 * d₀ ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧
      ∀ n : ℕ, Odd n → χ (n : ZMod D.natAbs) = (jacobiSym (d₀ : ℤ) n : ℂ) := by
  intro D hD χ
  have hD_def : D = if (d₀ : ℤ) % 4 = 1 then (d₀ : ℤ) else 4 * (d₀ : ℤ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminant_def (d₀ : ℤ)
  have hD_pos : (2 : ℤ) ≤ D := by
    rw [hD_def]; split_ifs <;> omega
  have hD_le : D ≤ 4 * (d₀ : ℤ) := by
    rw [hD_def]; split_ifs <;> omega
  have hnat_ge : 2 ≤ D.natAbs := by omega
  have hnat_le : D.natAbs ≤ 4 * d₀ := by omega
  have hprim : χ.IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD
  have hne1 : χ ≠ 1 := by
    intro h1
    have hD1 := (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) hD).mp h1
    omega
  refine ⟨hnat_ge, hnat_le, hprim, hne1, fun n hn => ?_⟩
  dsimp [χ]
  have hcast : (n : ZMod D.natAbs) = ((n : ℤ) : ZMod D.natAbs) := by simp
  rw [hcast, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  have hval := TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD hn
  rw [hval]
  congr 1
  rw [hD_def]
  split_ifs with hmod
  · rfl
  · have hn0 : n ≠ 0 := hn.pos.ne'
    have hcop2 : Nat.Coprime 2 n := hn.coprime_two_left
    rw [show 4 * (d₀ : ℤ) = ((2 : ℕ) : ℤ) ^ 2 * (d₀ : ℤ) by norm_num, jacobiSym.mul_left,
      jacobiSym_sq_left_eq_ite 2 hn0]
    split_ifs
    exact one_mul _

/-! ### 3. Pólya–Vinogradov over odd integers (`Range B` input) -/

theorem abs_sum_odd_jacobiSym_squarefree_le {d₀ : ℕ} (hd2 : 2 ≤ d₀) (hsf : Squarefree d₀)
    (X : ℕ) :
    |(∑ n ∈ (Finset.Icc 1 X).filter Odd, (jacobiSym (d₀ : ℤ) n : ℝ))| ≤
      4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) := by
  obtain ⟨hD_ge, hD_le, hprim, _, hval⟩ := fundamentalDiscriminantCharCast_odd_nat hd2 hsf
  set D : ℤ := TauCeti.Multiquadratic.fundamentalDiscriminant (d₀ : ℤ)
  have hD : Int.IsFundamentalDiscr D :=
    TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
      (Int.squarefree_natCast.mpr hsf)
  set q : ℕ := D.natAbs
  set χ : DirichletCharacter ℂ q :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hpart : Finset.Icc 1 X =
      (Finset.Icc 1 X).filter Odd ∪ (Finset.Icc 1 X).filter Even := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => (Nat.even_or_odd n).symm.imp (fun ho => ⟨h, ho⟩) (fun he => ⟨h, he⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint ((Finset.Icc 1 X).filter Odd) ((Finset.Icc 1 X).filter Even) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hn1).2) (Finset.mem_filter.mp hn2).2
  have heven : (Finset.Icc 1 X).filter Even = (Finset.Icc 1 (X / 2)).image (2 * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, k, by ring⟩
  have hinj : ∀ a ∈ Finset.Icc 1 (X / 2), ∀ b ∈ Finset.Icc 1 (X / 2), 2 * a = 2 * b → a = b :=
    fun _ _ _ _ h => by omega
  have hsum_split : (∑ n ∈ (Finset.Icc 1 X).filter Odd, χ (n : ZMod q)) =
      (∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q)) -
        χ 2 * (∑ m ∈ Finset.Icc 1 (X / 2), χ (m : ZMod q)) := by
    have hu := Finset.sum_union hdisj (f := fun n : ℕ => χ (n : ZMod q))
    rw [← hpart, heven, Finset.sum_image hinj] at hu
    have hmul : (∑ x ∈ Finset.Icc 1 (X / 2), χ ((2 * x : ℕ) : ZMod q)) =
        χ 2 * ∑ x ∈ Finset.Icc 1 (X / 2), χ (x : ZMod q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc : ((2 * x : ℕ) : ZMod q) = (2 : ZMod q) * (x : ZMod q) := Nat.cast_mul 2 x
      rw [hc]
      exact map_mul χ 2 (x : ZMod q)
    rw [hmul] at hu
    exact eq_sub_of_add_eq hu.symm
  have hIoc_eq : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)) =
      ∑ n ∈ Finset.Ioc (0 : ℤ) (M : ℤ), χ (n : ZMod q) := by
    intro M
    refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
      (fun n hn => by simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_Ioc]; omega)
      (fun a _ b _ h => Int.ofNat.inj h)
      (fun z hz => by
        simp only [Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
      (fun n _ => by simp)
  have hpv1 : ‖∑ n ∈ Finset.Icc 1 X, χ n‖ ≤ Real.sqrt q * (1 + Real.log q) := by
    rw [hIoc_eq X]
    exact hprim.norm_sum_Ioc_le_polyaVinogradov hD_ge 0 X
  have hpv2 : ‖∑ m ∈ Finset.Icc 1 (X / 2), χ m‖ ≤ Real.sqrt q * (1 + Real.log q) := by
    rw [hIoc_eq (X / 2)]
    exact hprim.norm_sum_Ioc_le_polyaVinogradov hD_ge 0 (X / 2)
  have h2_le : ‖χ 2‖ ≤ 1 := χ.norm_le_one 2
  have hnorm_odd : ‖∑ n ∈ (Finset.Icc 1 X).filter Odd, χ n‖ ≤
      2 * Real.sqrt q * (1 + Real.log q) := by
    rw [hsum_split]
    calc
      ‖(∑ n ∈ Finset.Icc 1 X, χ n) - χ 2 * ∑ m ∈ Finset.Icc 1 (X / 2), χ m‖
        ≤ ‖∑ n ∈ Finset.Icc 1 X, χ n‖ + ‖χ 2‖ * ‖∑ m ∈ Finset.Icc 1 (X / 2), χ m‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ Real.sqrt q * (1 + Real.log q) + 1 * (Real.sqrt q * (1 + Real.log q)) := by
          gcongr
      _ = 2 * Real.sqrt q * (1 + Real.log q) := by ring
  have hlhs_eq : (∑ n ∈ (Finset.Icc 1 X).filter Odd, χ n) =
      (((∑ n ∈ (Finset.Icc 1 X).filter Odd, (jacobiSym (d₀ : ℤ) n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun n hn => hval n (Finset.mem_filter.mp hn).2
  rw [hlhs_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm_odd
  have hq_le : (q : ℝ) ≤ 4 * (d₀ : ℝ) := by exact_mod_cast hD_le
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsqrt_le : Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (d₀ : ℝ) := by
    calc
      Real.sqrt (q : ℝ) ≤ Real.sqrt (4 * (d₀ : ℝ)) := Real.sqrt_le_sqrt hq_le
      _ = 2 * Real.sqrt (d₀ : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (4 * (d₀ : ℝ)) :=
    Real.log_le_log hq_pos hq_le
  have h1log_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    linarith [Real.log_nonneg this]
  calc
    |(∑ n ∈ (Finset.Icc 1 X).filter Odd, (jacobiSym (d₀ : ℤ) n : ℝ))|
      ≤ 2 * Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := hnorm_odd
    _ ≤ (2 * (2 * Real.sqrt (d₀ : ℝ))) * (1 + Real.log (4 * (d₀ : ℝ))) :=
        mul_le_mul (by linarith) (by linarith) h1log_nn (by positivity)
    _ = 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) := by ring

private lemma sum_moebius_gcd_eq_ite {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (∑ e ∈ s.divisors, if e ∣ n then (μ e : ℤ) else 0) =
      if Nat.Coprime s n then 1 else 0 := by
  have hg_ne : s.gcd n ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have h := congr_arg (· (s.gcd n)) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hdiv : (s.gcd n).divisors = s.divisors.filter (· ∣ n) := by
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, by omega⟩, h2⟩,
      fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h1, h2⟩, hg_ne⟩⟩
  rw [← Finset.sum_filter, ← hdiv, h]

/-- Möbius coprimality sifting + Pólya–Vinogradov gives a uniform $O(u^{11/20})$ bound over all
odd integers $1 \le n \le X$ for every non-square $u \ge 1$. -/
theorem exists_polyaVinogradov_odd_jacobiSym :
    ∃ C_pv > (0 : ℝ), ∀ (u : ℕ), 1 ≤ u → ¬ IsSquare u → ∀ (X : ℕ),
      |(∑ n ∈ (Finset.Icc 1 X).filter Odd, (jacobiSym (u : ℤ) n : ℝ))| ≤
        C_pv * (u : ℝ) ^ (11 / 20 : ℝ) := by
  obtain ⟨C_div, hC_div_pos, hC_div⟩ :=
    Nat.exists_pos_pow_card_primeFactors_mul_card_divisors_pow_le_mul_rpow
      (B := 1) zero_le_one 1 (ε := 1 / 20) (by norm_num)
  refine ⟨320 * C_div, by positivity, fun u hu hnsq X => ?_⟩
  obtain ⟨d₀, s, hd2, hs1, hsf, heq⟩ := sq_mul_squarefree_of_not_isSquare hu hnsq
  set S_odd : Finset ℕ := (Finset.Icc 1 X).filter Odd
  have hjac_expand : ∀ n ∈ S_odd, (jacobiSym (u : ℤ) n : ℝ) =
      ∑ e ∈ s.divisors,
        if e ∣ n then (μ e : ℝ) * (jacobiSym (d₀ : ℤ) n : ℝ) else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2.pos.ne'
    have hu_cast : (u : ℤ) = (s : ℤ) ^ 2 * (d₀ : ℤ) := by exact_mod_cast heq.symm
    rw [hu_cast, jacobiSym.mul_left, jacobiSym_sq_left_eq_ite s hn0, Int.cast_mul]
    have hm : ((if Nat.Coprime s n then (1 : ℤ) else 0 : ℤ) : ℝ) =
        ∑ e ∈ s.divisors, if e ∣ n then (μ e : ℝ) else 0 := by
      have := congr_arg (Int.cast (R := ℝ)) (sum_moebius_gcd_eq_ite hs1 n).symm
      simpa [Int.cast_sum] using this
    rw [hm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have hswap : (∑ n ∈ S_odd, (jacobiSym (u : ℤ) n : ℝ)) =
      ∑ e ∈ s.divisors,
        (μ e : ℝ) * ∑ n ∈ S_odd.filter (e ∣ ·),
          (jacobiSym (d₀ : ℤ) n : ℝ) := by
    rw [Finset.sum_congr rfl hjac_expand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter (fun n : ℕ => e ∣ n)]
  have Dinner : ∀ e ∈ s.divisors,
      |(μ e : ℝ) * ∑ n ∈ S_odd.filter (e ∣ ·),
        (jacobiSym (d₀ : ℤ) n : ℝ)| ≤
        4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) := by
    intro e he
    have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors he
    rw [abs_mul]
    have hmu_le : |(μ e : ℝ)| ≤ 1 := by
      have : |μ e| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      exact_mod_cast this
    by_cases hodd_e : Odd e
    · have hbij : (∑ n ∈ S_odd.filter (e ∣ ·),
          (jacobiSym (d₀ : ℤ) n : ℝ)) =
          (jacobiSym (d₀ : ℤ) e : ℝ) *
            ∑ m ∈ (Finset.Icc 1 (X / e)).filter Odd, (jacobiSym (d₀ : ℤ) m : ℝ) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun m _ => e * m)
          (fun m hm => ?_)
          (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)
          (fun n hn => ?_)
          (fun m hm => ?_)
        · simp only [S_odd, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          refine ⟨⟨⟨Nat.mul_pos (by omega) (by omega), ?_⟩, hodd_e.mul hm.2⟩, dvd_mul_right e m⟩
          exact (Nat.mul_le_mul_left e hm.1.2).trans (Nat.mul_div_le X e)
        · simp only [S_odd, Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨k, rfl⟩ := hn.2
          have hk_odd : Odd k := by
            rcases Nat.even_or_odd k with hek | hok
            · exfalso; exact (Nat.not_even_iff_odd.mpr hn.1.2) (hek.mul_left e)
            · exact hok
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk_odd⟩, rfl⟩
          · rcases eq_or_ne k 0 with rfl | _
            · simp at hn
            · omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (mul_comm k e ▸ hn.1.1.2)
        · have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have : NeZero e := ⟨by omega⟩
          have : NeZero m := ⟨by omega⟩
          rw [jacobiSym.mul_right, Int.cast_mul]
      rw [hbij, abs_mul]
      have hje : |(jacobiSym (d₀ : ℤ) e : ℝ)| ≤ 1 := by
        exact_mod_cast abs_jacobiSym_le_one (d₀ : ℤ) e
      have hsqf := abs_sum_odd_jacobiSym_squarefree_le hd2 hsf (X / e)
      have h12 : |(μ e : ℝ)| * |(jacobiSym (d₀ : ℤ) e : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (μ e : ℝ)]
      calc
        |(μ e : ℝ)| * (|(jacobiSym (d₀ : ℤ) e : ℝ)| *
            |∑ m ∈ (Finset.Icc 1 (X / e)).filter Odd, (jacobiSym (d₀ : ℤ) m : ℝ)|)
          = (|(μ e : ℝ)| * |(jacobiSym (d₀ : ℤ) e : ℝ)|) *
              |∑ m ∈ (Finset.Icc 1 (X / e)).filter Odd, (jacobiSym (d₀ : ℤ) m : ℝ)| := by ring
        _ ≤ 1 * (4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))) :=
            mul_le_mul h12 hsqf (abs_nonneg _) zero_le_one
        _ = 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) := one_mul _
    · have hemp : S_odd.filter (e ∣ ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        simp only [S_odd, Finset.mem_filter] at hn
        have he_ev : Even e := Nat.not_odd_iff_even.mp hodd_e
        obtain ⟨k, rfl⟩ := hn.2
        exact (Nat.not_even_iff_odd.mpr hn.1.2) (he_ev.mul_right k)
      rw [hemp, Finset.sum_empty, abs_zero, mul_zero]
      have hd_pos : (1 : ℝ) ≤ 4 * (d₀ : ℝ) := by
        have : (2 : ℝ) ≤ d₀ := by exact_mod_cast hd2
        linarith
      have hlog_nn : 0 ≤ Real.log (4 * (d₀ : ℝ)) := Real.log_nonneg hd_pos
      positivity
  have hsum_le : |(∑ n ∈ S_odd, (jacobiSym (u : ℤ) n : ℝ))| ≤
      (s.divisors.card : ℝ) * (4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))) := by
    rw [hswap]
    calc
      |∑ e ∈ s.divisors, (μ e : ℝ) *
          ∑ n ∈ S_odd.filter (e ∣ ·), (jacobiSym (d₀ : ℤ) n : ℝ)|
        ≤ ∑ e ∈ s.divisors, |(μ e : ℝ) *
            ∑ n ∈ S_odd.filter (e ∣ ·), (jacobiSym (d₀ : ℤ) n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ s.divisors, 4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ))) :=
          Finset.sum_le_sum Dinner
      _ = (s.divisors.card : ℝ) * (4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))) := by
          simp
  -- Bound each factor by powers of `u`:
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hs_le_u : (s : ℝ) ^ 2 ≤ (u : ℝ) := by
    have : s ^ 2 ≤ u := by rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this
  have hd_le_u : (d₀ : ℝ) ≤ (u : ℝ) := by
    have : d₀ ≤ u := by rw [← heq]; exact Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast this
  have hs_rpow : (s : ℝ) ^ (1 / 20 : ℝ) ≤ (u : ℝ) ^ (1 / 40 : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hs_sq : (s : ℝ) ≤ (u : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hs_nn]
      exact Real.sqrt_le_sqrt hs_le_u
    calc
      (s : ℝ) ^ (1 / 20 : ℝ) ≤ ((u : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow hs_nn hs_sq (by norm_num)
      _ = (u : ℝ) ^ (1 / 40 : ℝ) := by rw [← Real.rpow_mul hu_pos.le]; norm_num
  have hdiv_s : (s.divisors.card : ℝ) ≤ C_div * (u : ℝ) ^ (1 / 40 : ℝ) := by
    have h1 := hC_div s hs1
    simp only [one_pow, one_mul, pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hs_rpow hC_div_pos.le)
  have hsqrt_d : Real.sqrt (d₀ : ℝ) ≤ (u : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hd_le_u
  have hlog_4d : 1 + Real.log (4 * (d₀ : ℝ)) ≤ 80 * (u : ℝ) ^ (1 / 40 : ℝ) := by
    have h4d_pos : (0 : ℝ) < 4 * (d₀ : ℝ) := by positivity
    have hexp := Real.add_one_le_exp ((1 / 40 : ℝ) * Real.log (4 * (d₀ : ℝ)))
    rw [mul_comm, ← Real.rpow_def_of_pos h4d_pos] at hexp
    have h4pow : (4 : ℝ) ^ (1 / 40 : ℝ) ≤ 2 := by
      calc
        (4 : ℝ) ^ (1 / 40 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h4d_rpow : (4 * (d₀ : ℝ)) ^ (1 / 40 : ℝ) ≤ 2 * (u : ℝ) ^ (1 / 40 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg d₀)]
      exact mul_le_mul h4pow (Real.rpow_le_rpow (Nat.cast_nonneg d₀) hd_le_u (by norm_num))
        (by positivity) zero_le_two
    have hu40_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ (1 / 40 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    linarith
  have h1log_nn : 0 ≤ 1 + Real.log (4 * (d₀ : ℝ)) := by
    have : (1 : ℝ) ≤ 4 * (d₀ : ℝ) := by
      have : (2 : ℝ) ≤ d₀ := by exact_mod_cast hd2
      linarith
    linarith [Real.log_nonneg this]
  calc
    |(∑ n ∈ (Finset.Icc 1 X).filter Odd, (jacobiSym (u : ℤ) n : ℝ))|
      ≤ (s.divisors.card : ℝ) * (4 * Real.sqrt (d₀ : ℝ) * (1 + Real.log (4 * (d₀ : ℝ)))) := hsum_le
    _ ≤ (C_div * (u : ℝ) ^ (1 / 40 : ℝ)) *
          (4 * (u : ℝ) ^ (1 / 2 : ℝ) * (80 * (u : ℝ) ^ (1 / 40 : ℝ))) := by
        refine mul_le_mul hdiv_s ?_ (by positivity) (by positivity)
        exact mul_le_mul (by linarith) hlog_4d h1log_nn (by positivity)
    _ = 320 * C_div * ((u : ℝ) ^ (1 / 40 : ℝ) * (u : ℝ) ^ (1 / 2 : ℝ) * (u : ℝ) ^ (1 / 40 : ℝ)) :=
        by ring
    _ = 320 * C_div * (u : ℝ) ^ (11 / 20 : ℝ) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
        norm_num

/-! ### 4. Siegel–Walfisz over odd primes (`Range A` and equidistribution input) -/

/-- Uniform Siegel–Walfisz cancellation for $\sum_{p \le x,\ p\text{ odd prime}} \left(\frac{u}{p}\right)$
for every non-square $u \ge 1$ with $4 u \le (\log x)^B$. -/
theorem exists_siegelWalfisz_oddPrime_jacobiSym :
    ∃ c_sw > (0 : ℝ), ∀ (B : ℝ), 0 < B → ∃ C_sw > (0 : ℝ),
      ∀ (x : ℝ), 3 ≤ x →
      ∀ (u : ℕ), 1 ≤ u → ¬ IsSquare u → 4 * (u : ℝ) ≤ (Real.log x) ^ B →
        |(∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ))| ≤
          4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ) := by
  obtain ⟨c₃, hc₃_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  refine ⟨c₃, hc₃_pos, fun B hB => ?_⟩
  obtain ⟨C, hC_pos, hswB⟩ := hsw B hB
  refine ⟨C, hC_pos, fun x hx3 u hu hnsq hu_log => ?_⟩
  obtain ⟨d₀, s, hd2, hs1, hsf, heq⟩ := sq_mul_squarefree_of_not_isSquare hu hnsq
  obtain ⟨hD_ge, hD_le, _, hne1, hval⟩ := fundamentalDiscriminantCharCast_odd_nat hd2 hsf
  set D : ℤ := TauCeti.Multiquadratic.fundamentalDiscriminant (d₀ : ℤ)
  have hD : Int.IsFundamentalDiscr D :=
    TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant
      (Int.squarefree_natCast.mpr hsf)
  set q : ℕ := D.natAbs
  have _nz : NeZero q := ⟨by omega⟩
  set χ : DirichletCharacter ℂ q :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  -- Compare `oddPrimesLe x` sum of `jacobiSym u p` against all primes `p ≤ x` coprime to `q`:
  set P_all : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set P_cop : Finset ℕ := P_all.filter (·.Coprime q)
  have hq_le_4u : q ≤ 4 * u := by
    have hd_le_u : d₀ ≤ u := by rw [← heq]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hdiff_le : ‖(∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ)) -
      ∑ p ∈ P_cop, χ (p : ZMod q)‖ ≤ 8 * (u : ℝ) := by
    have h1 : oddPrimesLe x = P_all.filter Odd := by
      ext p; simp only [oddPrimesLe, P_all, Finset.mem_filter]; tauto
    have hs1_eq : ∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ) =
        ∑ p ∈ P_all, if Odd p then (jacobiSym (u : ℤ) p : ℂ) else 0 := by
      rw [h1]
      exact Finset.sum_filter Odd fun p => (jacobiSym (u : ℤ) p : ℂ)
    have hs2_eq : ∑ p ∈ P_cop, χ (p : ZMod q) =
        ∑ p ∈ P_all, if p.Coprime q then χ (p : ZMod q) else 0 := by
      dsimp [P_cop]
      exact Finset.sum_filter (fun p : ℕ => p.Coprime q) fun p => χ (p : ZMod q)
    rw [hs1_eq, hs2_eq, ← Finset.sum_sub_distrib]
    let term : ℕ → ℂ := fun p =>
      (if Odd p then (jacobiSym (u : ℤ) p : ℂ) else 0) -
        (if p.Coprime q then χ (p : ZMod q) else 0)
    have hvanish : ∀ p ∈ P_all, 4 * u < p → term p = 0 := by
      intro p hp hgt
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_odd : Odd p := hp_pr.eq_two_or_odd'.resolve_left (by omega)
      have hp_cop_q : p.Coprime q :=
        hp_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          not_le.mpr (lt_of_le_of_lt hq_le_4u hgt) (Nat.le_of_dvd (by omega) hdvd)
      have hs_le_u : s ≤ u := by
        have hs2 : s ≤ s ^ 2 := by nlinarith
        have : s ^ 2 ≤ u := by rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hs_cop_p : s.Coprime p :=
        (hp_pr.coprime_iff_not_dvd.mpr fun hdvd =>
          not_le.mpr (lt_of_le_of_lt (by omega : s ≤ 4 * u) hgt)
            (Nat.le_of_dvd (by omega) hdvd)).symm
      have hu_cast : (u : ℤ) = (s : ℤ) ^ 2 * (d₀ : ℤ) := by exact_mod_cast heq.symm
      have hj1 : jacobiSym (u : ℤ) p = jacobiSym (d₀ : ℤ) p := by
        rw [hu_cast, jacobiSym.mul_left, jacobiSym_sq_left_eq_ite s hp_pr.ne_zero]
        split_ifs
        simp
      have hj_eq : (jacobiSym (u : ℤ) p : ℂ) = χ (p : ZMod q) := by
        rw [hj1, hval p hp_odd]
      dsimp [term]
      split_ifs
      exact sub_eq_zero.mpr hj_eq
    have hsub_small : P_all.filter (· ≤ 4 * u) ⊆ Finset.Icc 1 (4 * u) := fun p hp => by
      simp only [P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    have hsum_eq : ∑ p ∈ P_all, term p = ∑ p ∈ P_all.filter (· ≤ 4 * u), term p := by
      rw [Finset.sum_filter (fun p : ℕ => p ≤ 4 * u) term]
      refine Finset.sum_congr rfl fun p hp => ?_
      split_ifs with hle
      · rfl
      · exact hvanish p hp (by omega)
    have hterm_le : ∀ p : ℕ, ‖term p‖ ≤ 2 := fun p => by
      dsimp [term]
      refine (norm_sub_le _ _).trans ?_
      have hb1 : ‖if Odd p then (jacobiSym (u : ℤ) p : ℂ) else 0‖ ≤ 1 := by
        split_ifs
        · rw [Complex.norm_intCast]
          exact_mod_cast abs_jacobiSym_le_one (u : ℤ) p
        · simp
      have hb2 : ‖if p.Coprime q then χ (p : ZMod q) else 0‖ ≤ 1 := by
        split_ifs
        · exact χ.norm_le_one p
        · simp
      linarith
    rw [hsum_eq]
    calc
      ‖∑ p ∈ P_all.filter (· ≤ 4 * u), term p‖
        ≤ ∑ p ∈ P_all.filter (· ≤ 4 * u), ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_all.filter (· ≤ 4 * u), (2 : ℝ) := Finset.sum_le_sum fun p _ => hterm_le p
      _ = ((P_all.filter (· ≤ 4 * u)).card : ℝ) * 2 := by simp
      _ ≤ ((Finset.Icc 1 (4 * u)).card : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_small)) zero_le_two
      _ = 8 * (u : ℝ) := by simp; ring
  -- Partition `P_cop` into reduced residue classes modulo `q`:
  set R_cop : Finset ℕ := (Finset.range q).filter (·.Coprime q)
  have hmaps : ∀ p ∈ P_cop, p % q ∈ R_cop := fun p hp => by
    have hcp : p.Coprime q := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime]
    exact hcp
  have hfiber : ∀ r ∈ R_cop,
      ∑ p ∈ P_cop.filter (fun p => p % q = r), χ (p : ZMod q) =
        (Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ (r : ZMod q) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cop⟩
    rw [Finset.mem_range] at hr_lt
    have hset_eq : P_cop.filter (fun p => p % q = r) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ (r : ℤ) [ZMOD q]) := by
      ext p
      simp only [P_cop, P_all, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hI, hp⟩, _⟩, hmod⟩
        refine ⟨hI, hp, ?_⟩
        rw [← hmod]
        exact (Int.modEq_iff_dvd.mpr ⟨(p / q : ℕ), by push_cast; linarith [Nat.div_add_mod p q]⟩).symm
      · rintro ⟨hI, hp, hmod⟩
        have hnat_mod : p ≡ r [MOD q] := Int.natCast_modEq_iff.mp hmod
        have hpm : p % q = r := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hnat_mod
          exact hnat_mod
        have hp_cop : p.Coprime q := by
          rw [← ZMod.isUnit_iff_coprime, ← ZMod.natCast_mod, hpm, ZMod.isUnit_iff_coprime]
          exact hr_cop
        exact ⟨⟨⟨hI, hp⟩, hp_cop⟩, hpm⟩
    have hval_r : ∀ p ∈ P_cop.filter (fun p => p % q = r), χ p = χ r := fun p hp => by
      have hpm : p % q = r := (Finset.mem_filter.mp hp).2
      congr 1
      rw [← ZMod.natCast_mod p q, hpm]
    rw [Finset.sum_congr rfl hval_r, Finset.sum_const, hset_eq, ← Nat.primeCountingMod_def,
      nsmul_eq_mul]
  have hP_cop_sum : ∑ p ∈ P_cop, χ p =
      ∑ r ∈ R_cop, (Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl hfiber
  have hsum_R_zero : ∑ r ∈ R_cop, χ r = 0 := by
    have h1 : ∑ r ∈ R_cop, χ r = ∑ r ∈ Finset.range q, χ r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hcp
      · rfl
      · symm
        exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime r q).mp hcp)
    have h2 : ∑ r ∈ Finset.range q, χ r = ∑ a : ZMod q, χ a := by
      symm
      refine Finset.sum_bij (fun (a : ZMod q) _ => a.val)
        (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a₁ _ a₂ _ h => ZMod.val_injective q h)
        (fun r hr => ⟨(r : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
        (fun a _ => by rw [ZMod.natCast_zmod_val])
    rw [h1, h2]
    exact MulChar.sum_eq_zero_of_ne_one hne1
  have hq_log : (q : ℝ) ≤ (Real.log x) ^ B :=
    (show (q : ℝ) ≤ 4 * (u : ℝ) by exact_mod_cast hq_le_4u).trans hu_log
  have hmain_cop : ‖∑ p ∈ P_cop, χ p‖ ≤
      4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
    rw [hP_cop_sum]
    set L : ℂ := ((TauCeti.Real.logIntegral x / (q.totient : ℝ) : ℝ) : ℂ)
    have hzero_L : ∑ r ∈ R_cop, L * χ r = 0 := by
      rw [← Finset.mul_sum, hsum_R_zero, mul_zero]
    rw [← sub_zero (∑ r ∈ R_cop, _), ← hzero_L, ← Finset.sum_sub_distrib]
    calc
      ‖∑ r ∈ R_cop, ((Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ r - L * χ r)‖
        ≤ ∑ r ∈ R_cop, ‖(Nat.primeCountingMod x q (r : ℤ) : ℂ) * χ r - L * χ r‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ R_cop, C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_cop : IsCoprime (r : ℤ) (q : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp hr).2
          have hsw_r := hswB x (by linarith) q (by omega) hq_log (r : ℤ) hr_cop
          rw [← sub_mul, norm_mul]
          have hnorm_sub : ‖(Nat.primeCountingMod x q (r : ℤ) : ℂ) - L‖ =
              |(Nat.primeCountingMod x q (r : ℤ) : ℝ) -
                TauCeti.Real.logIntegral x / (q.totient : ℝ)| := by
            dsimp [L]
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm_sub]
          exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one r)).trans hsw_r
      _ = (R_cop.card : ℝ) * (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) := by simp
      _ ≤ (4 * (u : ℝ)) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by
          have hcard_le : (R_cop.card : ℝ) ≤ 4 * (u : ℝ) := by
            have h1 : R_cop.card ≤ (Finset.range q).card := Finset.card_filter_le _ _
            rw [Finset.card_range] at h1
            exact_mod_cast h1.trans hq_le_4u
          have hnn : 0 ≤ C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by positivity
          calc
            (R_cop.card : ℝ) * (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
              ≤ (4 * (u : ℝ)) * (C * x * Real.exp (-c₃ * Real.sqrt (Real.log x))) :=
                mul_le_mul_of_nonneg_right hcard_le hnn
            _ = 4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := by ring
  have hreal_norm : |(∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ))| =
      ‖∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ)‖ := by
    have hcast_sum : (∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ)) =
        (((∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal_norm]
  calc
    ‖∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ)‖
      = ‖(∑ p ∈ P_cop, χ (p : ZMod q)) +
          ((∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ)) - ∑ p ∈ P_cop, χ (p : ZMod q))‖ := by
          congr 1; ring
    _ ≤ ‖∑ p ∈ P_cop, χ (p : ZMod q)‖ +
          ‖(∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℂ)) - ∑ p ∈ P_cop, χ (p : ZMod q)‖ :=
        norm_add_le _ _
    _ ≤ 4 * (u : ℝ) * C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) + 8 * (u : ℝ) :=
        add_le_add hmain_cop hdiff_le

/-! ### 5. Uniform Burgess cutoff above $x^{26/100}$ (`Range C` input) -/

private lemma legendreSum_eq_sum_primeLegendreChar {p : ℕ} [Fact p.Prime] (N : ℕ) :
    ((legendreSum p N : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + (N : ℤ)),
        BurgessPrimeBound.primeLegendreChar p (n : ZMod p) := by
  unfold legendreSum
  rw [Int.cast_sum, Complex.ofReal_sum, zero_add]
  refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
    (fun n hn => by simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_Ioc]; omega)
    (fun a _ b _ h => Int.ofNat.inj h)
    (fun z hz => by
      simp only [Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
    (fun n _ => ?_)
  rw [BurgessPrimeBound.primeLegendreChar_apply, ← jacobiSym.legendreSym.to_jacobiSym,
    legendreSym, Int.cast_natCast, Complex.ofReal_intCast]

/-- Uniform Burgess sub-quarter cutoff: for every $\varepsilon > 0$, there exists $X_B \ge 3$ such
that for all $x \ge X_B$, all odd primes $p \le x$, and all $\ell \ge x^{26/100}$,
$|S_\ell(p)| < (\varepsilon / 2) \ell$. -/
theorem exists_burgess_uniform_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ X_B ≥ (3 : ℝ), ∀ {x : ℝ}, X_B ≤ x →
      ∀ p ∈ oddPrimesLe x, ∀ ℓ : ℕ, x ^ (26 / 100 : ℝ) ≤ (ℓ : ℝ) →
        |(legendreSum p ℓ : ℝ)| < (ε / 2) * (ℓ : ℝ) := by
  obtain ⟨_, _, η, hη_pos, C₁, hC₁_pos, hburg⟩ :=
    BurgessPrimeBound.exists_burgess_subquarter_power_saving (δ := 1 / 100) (by norm_num)
  -- Threshold `P₁` where both `C₁ * p^{-η} ≤ ε / 4` and `2 * √p * (1 + log p) ≤ (ε / 4) * p`:
  have hpv_lim : Tendsto (fun t : ℝ => 2 * Real.sqrt t * (1 + Real.log t) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun t : ℝ => 2 * (Real.log t / t ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero).const_mul 2
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := by linarith
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    field_simp
    rw [hsq]
    ring
  have hburg_lim : Tendsto (fun t : ℝ => C₁ * t ^ (-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη_pos).const_mul C₁
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp (((tendsto_order.mp hpv_lim).2 (ε / 4) (by positivity)).and
    (((tendsto_order.mp hburg_lim).2 (ε / 4) (by positivity)).and (eventually_ge_atTop (3 : ℝ))))
  let X_B : ℝ := max 3 ((4 * P₁ / ε + 1) ^ (100 / 26 : ℝ))
  refine ⟨X_B, le_max_left _ _, fun {x} hx p hp ℓ hℓ => ?_⟩
  rcases Finset.mem_filter.mp hp with ⟨hp_Icc, hp_pr, hp_odd⟩
  have hp2 : p ≠ 2 := fun h2 => by subst h2; exact absurd hp_odd (by decide)
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hp_le_x : (p : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans (Nat.floor_le (by linarith))
  by_cases hp_big : P₁ ≤ (p : ℝ)
  · obtain ⟨hpv_lt, hbg_lt, _⟩ := hP₁ (p : ℝ) hp_big
    have : Fact p.Prime := ⟨hp_pr⟩
    have hne1 : BurgessPrimeBound.primeLegendreChar p ≠ 1 :=
      BurgessPrimeBound.primeLegendreChar_ne_one hp2
    by_cases hℓ_lt_p : ℓ < p
    · have hp_26 : (p : ℝ) ^ ((1 / 4 : ℝ) + 1 / 100) ≤ (ℓ : ℝ) := by
        rw [show (1 / 4 : ℝ) + 1 / 100 = 26 / 100 by norm_num]
        exact (Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_x (by norm_num)).trans hℓ
      have hb := hburg p (BurgessPrimeBound.primeLegendreChar p) hne1 0 ℓ hp_26
      have hleg := legendreSum_eq_sum_primeLegendreChar (p := p) ℓ
      have hnorm : |(legendreSum p ℓ : ℝ)| ≤ C₁ * (ℓ : ℝ) * (p : ℝ) ^ (-η) := by
        have := Complex.norm_real (legendreSum p ℓ : ℝ) ▸ congr_arg Norm.norm hleg
        rw [Real.norm_eq_abs] at this
        linarith
      have hℓ_pos : (0 : ℝ) < ℓ := by
        have hx_rpow_pos : (0 : ℝ) < x ^ (26 / 100 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        linarith
      calc
        |(legendreSum p ℓ : ℝ)| ≤ (C₁ * (p : ℝ) ^ (-η)) * (ℓ : ℝ) := by linarith
        _ < (ε / 4) * (ℓ : ℝ) := mul_lt_mul_of_pos_right hbg_lt hℓ_pos
        _ < (ε / 2) * (ℓ : ℝ) := by nlinarith
    · push Not at hℓ_lt_p
      rw [legendreSum_mod_prime hp_pr hp_odd ℓ]
      have hpv := BurgessPrimeBound.norm_sum_Ioc_nat_mulChar_le_polyaVinogradov hne1 0 (ℓ % p)
      have hleg := legendreSum_eq_sum_primeLegendreChar (p := p) (ℓ % p)
      have hbij : (∑ n ∈ Finset.Ioc (0 : ℤ) ((0 : ℤ) + ((ℓ % p : ℕ) : ℤ)),
          BurgessPrimeBound.primeLegendreChar p (n : ZMod p)) =
          ∑ n ∈ Finset.Ioc 0 (ℓ % p), BurgessPrimeBound.primeLegendreChar p (n : ZMod p) := by
        rw [zero_add]
        symm
        refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
          (fun n hn => by simp only [Finset.mem_Ioc] at hn ⊢; omega)
          (fun a _ b _ h => Int.ofNat.inj h)
          (fun z hz => by
            simp only [Finset.mem_Ioc] at hz
            exact ⟨z.toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
          (fun n _ => by simp)
      rw [hbij] at hleg
      have hnorm : |(legendreSum p (ℓ % p) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
        have := Complex.norm_real (legendreSum p (ℓ % p) : ℝ) ▸ congr_arg Norm.norm hleg
        rw [Real.norm_eq_abs] at this
        linarith
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
      have hpv_p : 2 * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) < (ε / 4) * (p : ℝ) :=
        (div_lt_iff₀ hp_pos).mp hpv_lt
      have hp_le_ℓ : (p : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_lt_p
      nlinarith
  · push Not at hp_big
    have hP1_ge3 : (3 : ℝ) ≤ P₁ := (hP₁ P₁ le_rfl).2.2
    have habs_le : |(legendreSum p ℓ : ℝ)| ≤ (p : ℝ) := by
      exact_mod_cast abs_legendreSum_le_prime hp_pr hp_odd ℓ
    have hx_ge : (4 * P₁ / ε + 1) ^ (100 / 26 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hbase_pos : 0 < 4 * P₁ / ε + 1 := by positivity
    have hℓ_gt : 4 * P₁ / ε + 1 ≤ (ℓ : ℝ) := by
      calc
        4 * P₁ / ε + 1 = ((4 * P₁ / ε + 1) ^ (100 / 26 : ℝ)) ^ (26 / 100 : ℝ) := by
          rw [← Real.rpow_mul hbase_pos.le]; norm_num
        _ ≤ x ^ (26 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hx_ge (by norm_num)
        _ ≤ (ℓ : ℝ) := hℓ
    have hP_lt : P₁ < (ε / 4) * (ℓ : ℝ) := by
      have h1 : 4 * P₁ < ε * (ℓ : ℝ) := by
        have := (div_lt_iff₀ hε).mp (show 4 * P₁ / ε < (ℓ : ℝ) by linarith)
        linarith
      linarith
    nlinarith

end JSP000814

