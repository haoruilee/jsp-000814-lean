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

public import JSP000814.FourthMoment

/-!
# JSP-000814 (Erdős Problem #981): Average Balance Ranges for Quadratic Character Sums

Proves both formulations of Erdős Problem #981 (`JSP-000814`):
1. **First-passage average range** (`Erdos981.erdos_981.variants.first_time`, Tang and Zhang 2025,
   `arXiv:2512.24631`, `[TaZh25]`): for every $\varepsilon > 0$, there exists $c'_\varepsilon > 0$
   such that
   $$\sum_{p < x} f'_\varepsilon(p) \sim c'_\varepsilon \frac{x}{\log x} \qquad (x \to \infty).$$
2. **Eventual average range** (`Erdos981.erdos_981`, Elliott 1969, `[El69]`): for every
   $\varepsilon > 0$, there exists $c_\varepsilon > 0$ such that
   $$\sum_{p < x} f_\varepsilon(p) \sim c_\varepsilon \frac{x}{\log x} \qquad (x \to \infty).$$
-/

@[expose] public section

open Asymptotics Finset Filter Real
open scoped Topology

namespace JSP000814

/-! ### 1. Joint equidistribution of `(jacobiSym q p)_{q ≤ L}` over odd primes -/

/-- Primes in `[1, L]`. -/
def primesLe (L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter Nat.Prime

/-- Sign vector of Legendre symbols `(q / p) = +1` for primes `q ≤ L`. -/
def primeSignVec (L p : ℕ) : {q // q ∈ primesLe L} → Bool :=
  fun q => decide (jacobiSym (q.1 : ℤ) p = 1)

private lemma tendsto_finset_sum_atTop {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ) (l : ι → ℝ)
    (h : ∀ i ∈ S, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun x : ℝ => ∑ i ∈ S, g i x) atTop (𝓝 (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma prime_not_dvd_prod {q₀ : ℕ} (hq₀ : q₀.Prime) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ q₀) : ¬ (q₀ ∣ ∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Nat.dvd_one]
    exact hq₀.ne_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    intro hdvd
    rcases hq₀.dvd_mul.mp hdvd with hda | hds
    · obtain ⟨ha_pr, ha_ne⟩ := hS a (Finset.mem_insert_self a s)
      rcases ha_pr.eq_one_or_self_of_dvd q₀ hda with h1 | heq
      · exact hq₀.ne_one h1
      · exact ha_ne heq.symm
    · exact ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) hds

private lemma not_isSquare_prod_primes {T : Finset ℕ} (hT_ne : T.Nonempty)
    (hT_pr : ∀ q ∈ T, q.Prime) : ¬ IsSquare (∏ q ∈ T, q) := by
  obtain ⟨q₀, hq₀_mem⟩ := hT_ne
  have hq₀_pr : q₀.Prime := hT_pr q₀ hq₀_mem
  have hprod_eq : (∏ q ∈ T, q) = q₀ * ∏ q ∈ T.erase q₀, q :=
    (Finset.mul_prod_erase T id hq₀_mem).symm
  rintro ⟨r, hr⟩
  have hq₀_dvd_r2 : q₀ ∣ r * r := by
    rw [← hr, hprod_eq]
    exact dvd_mul_right q₀ _
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hq₀_pr.dvd_mul.mp hq₀_dvd_r2 <;>
  · have heq : q₀ * (∏ q ∈ T.erase q₀, q) = q₀ * (q₀ * (k * k)) := by
      calc
        q₀ * (∏ q ∈ T.erase q₀, q) = ∏ q ∈ T, q := hprod_eq.symm
        _ = (q₀ * k) * (q₀ * k) := hr
        _ = q₀ * (q₀ * (k * k)) := by ring
    have hdvd_erase : q₀ ∣ ∏ q ∈ T.erase q₀, q :=
      ⟨k * k, Nat.eq_of_mul_eq_mul_left hq₀_pr.pos heq⟩
    refine prime_not_dvd_prod hq₀_pr (fun q hq => ?_) hdvd_erase
    rcases Finset.mem_erase.mp hq with ⟨hne, hmem⟩
    exact ⟨hT_pr q hmem, hne⟩

private lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ) :
    (∏ q ∈ S, (1 + g q)) = ∑ T ∈ S.powerset, ∏ q ∈ T, g q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact has (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    have hinj : ∀ u ∈ s.powerset, ∀ v ∈ s.powerset, insert a u = insert a v → u = v := by
      intro u hu v hv heq
      have hau : a ∉ u := fun h => has (Finset.mem_powerset.mp hu h)
      have hav : a ∉ v := fun h => has (Finset.mem_powerset.mp hv h)
      have := congr_arg (fun w => w.erase a) heq
      simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hmul : (∑ x ∈ s.powerset, ∏ q ∈ insert a x, g q) =
        g a * ∑ x ∈ s.powerset, ∏ q ∈ x, g q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hax : a ∉ x := fun h => has (Finset.mem_powerset.mp hx h)
      exact Finset.prod_insert hax
    rw [hmul]
    ring

private lemma prod_jacobiSym_nat (T : Finset ℕ) (p : ℕ) :
    (∏ q ∈ T, (jacobiSym (q : ℤ) p : ℝ)) = (jacobiSym ((∏ q ∈ T, q : ℕ) : ℤ) p : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ih, Nat.cast_mul, jacobiSym.mul_left,
      Int.cast_mul]

/-- Each fixed sign assignment $\sigma \in \{\pm 1\}^{\pi(L)}$ occurs with asymptotic density
$2^{-\pi(L)}$ among odd primes $p \le x$ with $p > L$ (`Lemma 3.1` of `[TaZh25]`). -/
theorem tendsto_primeSignVec_density (L : ℕ) (σ : {q // q ∈ primesLe L} → Bool) :
    Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ (primesLe L).card)) := by
  let P_L : Finset ℕ := primesLe L
  let sgn : ℕ → ℝ := fun q => if hq : q ∈ P_L then (if σ ⟨q, hq⟩ then 1 else -1) else 1
  let ind : ℕ → ℝ := fun p =>
    (1 / 2 : ℝ) ^ P_L.card * ∏ q ∈ P_L, (1 + sgn q * (jacobiSym (q : ℤ) p : ℝ))
  have hind_lim : Tendsto (fun x : ℝ => (∑ p ∈ oddPrimesLe x, ind p) / ((oddPrimesLe x).card : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ P_L.card)) := by
    have hexpand : ∀ p : ℕ, ind p =
        (1 / 2 : ℝ) ^ P_L.card * ∑ T ∈ P_L.powerset,
          (∏ q ∈ T, sgn q) * (jacobiSym ((∏ q ∈ T, q : ℕ) : ℤ) p : ℝ) := by
      intro p
      dsimp [ind]
      rw [prod_one_add_eq_sum_powerset]
      congr 1
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_mul_distrib, prod_jacobiSym_nat]
    have hT_zero : ∀ T ∈ P_L.powerset.erase ∅,
        Tendsto (fun x : ℝ =>
          ((∏ q ∈ T, sgn q) * ∑ p ∈ oddPrimesLe x, (jacobiSym ((∏ q ∈ T, q : ℕ) : ℤ) p : ℝ)) /
            ((oddPrimesLe x).card : ℝ)) atTop (𝓝 0) := by
      intro T hT
      rcases Finset.mem_erase.mp hT with ⟨hT_ne_empty, hT_pow⟩
      have hT_sub : T ⊆ P_L := Finset.mem_powerset.mp hT_pow
      have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_ne_empty
      have hT_pr : ∀ q ∈ T, q.Prime := fun q hq => (Finset.mem_filter.mp (hT_sub hq)).2
      set u : ℕ := ∏ q ∈ T, q
      have hu1 : 1 ≤ u := Finset.one_le_prod fun q hq => (hT_pr q hq).pos
      have hnsq : ¬ IsSquare u := not_isSquare_prod_primes hT_ne hT_pr
      obtain ⟨c_sw, hc_sw_pos, hsw_all⟩ := exists_siegelWalfisz_oddPrime_jacobiSym
      obtain ⟨C_sw, hC_sw_pos, hsw⟩ := hsw_all 1 zero_lt_one
      obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
      have hsw_zero : Tendsto (fun x : ℝ =>
          |(∏ q ∈ T, sgn q)| * ((8 * (u : ℝ) * C_sw) * (Real.log x * Real.exp (-c_sw * Real.sqrt (Real.log x))) +
            (16 * (u : ℝ)) * (Real.log x / x))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.log x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
            atTop (𝓝 0) := by
          have hu_lim : Tendsto (fun x : ℝ => c_sw * Real.sqrt (Real.log x)) atTop atTop :=
            (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc_sw_pos
          have hexp2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu_lim).const_mul (1 / c_sw ^ 2)
          rw [mul_zero] at hexp2
          refine hexp2.congr' ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
          have hsq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx1)
          dsimp [Function.comp]
          rw [mul_pow, hsq, neg_mul]
          field_simp
        have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
        simpa using ((h1.const_mul (8 * (u : ℝ) * C_sw)).add
          (h2.const_mul (16 * (u : ℝ)))).const_mul |(∏ q ∈ T, sgn q)|
      refine squeeze_zero_norm' ?_ hsw_zero
      filter_upwards [eventually_ge_atTop (max X_pnt (Real.exp (4 * (u : ℝ)) + 3))] with x hx
      have hx_pnt : X_pnt ≤ x := (le_max_left _ _).trans hx
      have hx_exp : Real.exp (4 * (u : ℝ)) + 3 ≤ x := (le_max_right _ _).trans hx
      have hx3 : (3 : ℝ) ≤ x := by linarith [Real.exp_pos (4 * (u : ℝ))]
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have h4u_log : 4 * (u : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        calc
          4 * (u : ℝ) = Real.log (Real.exp (4 * (u : ℝ))) := (Real.log_exp _).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (by linarith)
      have hpnt := hXpnt x hx_pnt
      have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) := lt_of_lt_of_le (by positivity) hpnt
      have hsw_u := hsw x hx3 u hu1 hnsq h4u_log
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpi_pos]
      have hdiv_le : |∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ)| / ((oddPrimesLe x).card : ℝ) ≤
          (4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ)) *
            (2 * Real.log x / x) := by
        rw [div_le_iff₀ hpi_pos]
        have hinv : 1 ≤ (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log x)).mp hpnt
          rw [div_mul_eq_mul_div, one_le_div hx_pos]
          linarith
        calc
          |∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ)|
            ≤ 4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ) := hsw_u
          _ ≤ (4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ)) *
                ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ)) :=
              le_mul_of_one_le_right (by positivity) hinv
          _ = ((4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ)) *
                (2 * Real.log x / x)) * ((oddPrimesLe x).card : ℝ) := by ring
      calc
        |∏ q ∈ T, sgn q| * |∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ)| / ((oddPrimesLe x).card : ℝ)
          = |∏ q ∈ T, sgn q| *
              (|∑ p ∈ oddPrimesLe x, (jacobiSym (u : ℤ) p : ℝ)| / ((oddPrimesLe x).card : ℝ)) :=
            mul_div_assoc _ _ _
        _ ≤ |∏ q ∈ T, sgn q| *
              ((4 * (u : ℝ) * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8 * (u : ℝ)) *
                (2 * Real.log x / x)) :=
            mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)
        _ = |∏ q ∈ T, sgn q| *
              ((8 * (u : ℝ) * C_sw) * (Real.log x * Real.exp (-c_sw * Real.sqrt (Real.log x))) +
                (16 * (u : ℝ)) * (Real.log x / x)) := by
            congr 1
            field_simp
            ring
    have hsum_erase : Tendsto (fun x : ℝ =>
        ∑ T ∈ P_L.powerset.erase ∅,
          ((∏ q ∈ T, sgn q) * ∑ p ∈ oddPrimesLe x, (jacobiSym ((∏ q ∈ T, q : ℕ) : ℤ) p : ℝ)) /
            ((oddPrimesLe x).card : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_atTop (P_L.powerset.erase ∅) _ (fun _ => 0) hT_zero
    have htotal := (tendsto_const_nhds (x := (1 : ℝ)).add hsum_erase).const_mul ((1 / 2 : ℝ) ^ P_L.card)
    simp only [add_zero, mul_one] at htotal
    obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
    refine htotal.congr' ?_
    filter_upwards [eventually_ge_atTop (max X_pnt 3)] with x hx
    have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) := by
      have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      exact lt_of_lt_of_le (by positivity) (hXpnt x ((le_max_left _ _).trans hx))
    simp_rw [hexpand, ← Finset.mul_sum]
    rw [mul_div_assoc]
    congr 1
    have hcomm : (∑ p ∈ oddPrimesLe x, ∑ T ∈ P_L.powerset,
          (∏ q ∈ T, sgn q) * (jacobiSym ((∏ q ∈ T, q : ℕ) : ℤ) p : ℝ)) =
        ∑ T ∈ P_L.powerset, (∏ q ∈ T, sgn q) *
          ∑ p ∈ oddPrimesLe x, (jacobiSym ((∏ q ∈ T, q : ℕ) : ℤ) p : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
    rw [hcomm, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P_L), add_div, Finset.sum_div]
    simp [div_self hpi_pos.ne']
  have herr_zero : Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ) -
        (∑ p ∈ oddPrimesLe x, ind p) / ((oddPrimesLe x).card : ℝ)) atTop (𝓝 0) := by
    obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
    have hbound : Tendsto (fun x : ℝ => ((L : ℝ) + 1) * (2 * Real.log x / x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      simpa [mul_div_assoc] using (h1.const_mul 2).const_mul ((L : ℝ) + 1)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (max X_pnt 3)] with x hx
    have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpnt := hXpnt x ((le_max_left _ _).trans hx)
    have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) := lt_of_lt_of_le (by positivity) hpnt
    have hind_gt : ∀ p ∈ oddPrimesLe x, L < p →
        ind p = if primeSignVec L p = σ then 1 else 0 := by
      intro p hp hLp
      rcases Finset.mem_filter.mp hp with ⟨_, hp_pr, _⟩
      by_cases heq : primeSignVec L p = σ
      · simp only [heq, ↓reduceIte]
        dsimp [ind]
        have hfactors : ∀ q ∈ P_L, 1 + sgn q * (jacobiSym (q : ℤ) p : ℝ) = 2 := by
          intro q hq
          have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
          have hq_le : q ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
          have hcop : Nat.Coprime q p :=
            (hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_pr.pos (hq_le.trans_lt hLp))).symm
          have hnz : jacobiSym (q : ℤ) p ≠ 0 := by
            rw [Ne, jacobiSym.eq_zero_iff]
            rintro ⟨_, hnot⟩
            exact hnot (by simpa [Int.gcd_natCast_natCast] using hcop)
          have hbit := congr_fun heq ⟨q, hq⟩
          dsimp [primeSignVec, sgn] at hbit ⊢
          simp only [hq, ↓reduceDIte]
          rcases jacobiSym.trichotomy (q : ℤ) p with h0 | h1 | hm1
          · exact absurd h0 hnz
          · simp only [h1, decide_true] at hbit
            rw [← hbit, h1]; norm_num
          · simp only [hm1, show (-1 : ℤ) ≠ 1 by decide, decide_false] at hbit
            rw [← hbit, hm1]; norm_num
        rw [Finset.prod_congr rfl hfactors, Finset.prod_const, ← mul_pow]
        norm_num
      · simp only [heq, ↓reduceIte]
        have hex : ∃ q : {q // q ∈ P_L}, primeSignVec L p q ≠ σ q := by
          by_contra hall
          push Not at hall
          exact heq (funext hall)
        obtain ⟨⟨q, hq⟩, hne_q⟩ := hex
        have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
        have hq_le : q ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have hcop : Nat.Coprime q p :=
          (hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_pr.pos (hq_le.trans_lt hLp))).symm
        have hnz : jacobiSym (q : ℤ) p ≠ 0 := by
          rw [Ne, jacobiSym.eq_zero_iff]
          rintro ⟨_, hnot⟩
          exact hnot (by simpa [Int.gcd_natCast_natCast] using hcop)
        have hzero : 1 + sgn q * (jacobiSym (q : ℤ) p : ℝ) = 0 := by
          dsimp [primeSignVec, sgn] at hne_q ⊢
          simp only [hq, ↓reduceDIte]
          rcases jacobiSym.trichotomy (q : ℤ) p with h0 | h1 | hm1
          · exact absurd h0 hnz
          · simp only [h1, decide_true] at hne_q
            cases hσ : σ ⟨q, hq⟩
            · rw [h1]; norm_num
            · exact absurd hσ.symm hne_q
          · simp only [hm1, show (-1 : ℤ) ≠ 1 by decide, decide_false] at hne_q
            cases hσ : σ ⟨q, hq⟩
            · exact absurd hσ.symm hne_q
            · rw [hm1]; norm_num
        dsimp [ind]
        rw [Finset.prod_eq_zero hq hzero, mul_zero]
    have hind_bounds : ∀ p : ℕ, 0 ≤ ind p ∧ ind p ≤ 1 := by
      intro p
      have hf_bounds : ∀ q ∈ P_L,
          0 ≤ 1 + sgn q * (jacobiSym (q : ℤ) p : ℝ) ∧
            1 + sgn q * (jacobiSym (q : ℤ) p : ℝ) ≤ 2 := by
        intro q hq
        have hsgn_abs : |sgn q| = 1 := by
          dsimp [sgn]; simp only [hq, ↓reduceDIte]; split_ifs <;> norm_num
        have hjac_abs : |(jacobiSym (q : ℤ) p : ℝ)| ≤ 1 := by
          exact_mod_cast abs_jacobiSym_le_one (q : ℤ) p
        have hprod_abs : |sgn q * (jacobiSym (q : ℤ) p : ℝ)| ≤ 1 := by
          rw [abs_mul, hsgn_abs, one_mul]; exact hjac_abs
        exact ⟨by linarith [(abs_le.mp hprod_abs).1], by linarith [(abs_le.mp hprod_abs).2]⟩
      dsimp [ind]
      refine ⟨mul_nonneg (by positivity) (Finset.prod_nonneg fun q hq => (hf_bounds q hq).1), ?_⟩
      calc
        (1 / 2 : ℝ) ^ P_L.card * ∏ q ∈ P_L, (1 + sgn q * (jacobiSym (q : ℤ) p : ℝ))
          ≤ (1 / 2 : ℝ) ^ P_L.card * ∏ _q ∈ P_L, (2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            gcongr with q hq
            · intro i hi; exact (hf_bounds i hi).1
            · exact (hf_bounds q hq).2
        _ = 1 := by rw [Finset.prod_const, ← mul_pow]; norm_num
    have hdiff_le : |(((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) -
        ∑ p ∈ oddPrimesLe x, ind p| ≤ (L : ℝ) + 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not (oddPrimesLe x) (fun p => L < p)]
      have hgt_eq : ∑ p ∈ (oddPrimesLe x).filter (fun p => L < p), ind p =
          (((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) := by
        have h1 : ∑ p ∈ (oddPrimesLe x).filter (fun p => L < p), ind p =
            ∑ p ∈ (oddPrimesLe x).filter (fun p => L < p),
              if primeSignVec L p = σ then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hLp⟩
          exact hind_gt p hp_mem hLp
        rw [h1, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hgt_eq]
      have habs_sub : |(((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) -
          ((((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) +
            ∑ p ∈ (oddPrimesLe x).filter (fun p => ¬ L < p), ind p)| =
          ∑ p ∈ (oddPrimesLe x).filter (fun p => ¬ L < p), ind p := by
        rw [sub_add_cancel_left, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun p _ => (hind_bounds p).1)]
      rw [habs_sub]
      calc
        ∑ p ∈ (oddPrimesLe x).filter (fun p => ¬ L < p), ind p
          ≤ ∑ _p ∈ (oddPrimesLe x).filter (fun p => ¬ L < p), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => (hind_bounds p).2
        _ = (((oddPrimesLe x).filter (fun p => ¬ L < p)).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 L).card : ℝ) := by
            have hsub : (oddPrimesLe x).filter (fun p => ¬ L < p) ⊆ Finset.Icc 1 L := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp_mem, hle⟩
              have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
              exact Finset.mem_Icc.mpr ⟨hp1, by omega⟩
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (L : ℝ) + 1 := by rw [Nat.card_Icc, Nat.add_sub_cancel]; linarith
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hpi_pos, div_le_iff₀ hpi_pos]
    have hinv : 1 ≤ (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log x)).mp hpnt
      rw [div_mul_eq_mul_div, one_le_div hx_pos]
      linarith
    calc
      |(((oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ)).card : ℝ) -
          ∑ p ∈ oddPrimesLe x, ind p|
        ≤ (L : ℝ) + 1 := hdiff_le
      _ ≤ ((L : ℝ) + 1) * ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hinv
      _ = ((L : ℝ) + 1) * (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by ring
  simpa using herr_zero.add hind_lim

/-! ### 2. Asymptotic density for any predicate determined by `(legendreSum p N)_{N ≤ L}` -/

private lemma jacobiSym_eq_of_primeSignVec_eq {L p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hL₁ : L < p₁) (hp₂ : p₂.Prime) (hL₂ : L < p₂)
    (hvec : primeSignVec L p₁ = primeSignVec L p₂) :
    ∀ n ≤ L, jacobiSym (n : ℤ) p₁ = jacobiSym (n : ℤ) p₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnL
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [jacobiSym.zero_left hp₁.one_lt, jacobiSym.zero_left hp₂.one_lt]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    set q : ℕ := n.minFac
    have hq_pr : q.Prime := Nat.minFac_prime hn1
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_le_n : q ≤ n := Nat.minFac_le (by omega)
    have hq_mem : q ∈ primesLe L :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.pos, hq_le_n.trans hnL⟩, hq_pr⟩
    have hq_eq : jacobiSym (q : ℤ) p₁ = jacobiSym (q : ℤ) p₂ := by
      have hcop1 : Nat.Coprime q p₁ :=
        (hp₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_pr.pos ((hq_le_n.trans hnL).trans_lt hL₁))).symm
      have hcop2 : Nat.Coprime q p₂ :=
        (hp₂.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_pr.pos ((hq_le_n.trans hnL).trans_lt hL₂))).symm
      have hnz1 : jacobiSym (q : ℤ) p₁ ≠ 0 := by
        rw [Ne, jacobiSym.eq_zero_iff]
        rintro ⟨_, hnot⟩; exact hnot (by simpa [Int.gcd_natCast_natCast] using hcop1)
      have hnz2 : jacobiSym (q : ℤ) p₂ ≠ 0 := by
        rw [Ne, jacobiSym.eq_zero_iff]
        rintro ⟨_, hnot⟩; exact hnot (by simpa [Int.gcd_natCast_natCast] using hcop2)
      have hbit := congr_fun hvec ⟨q, hq_mem⟩
      dsimp [primeSignVec] at hbit
      rcases jacobiSym.trichotomy (q : ℤ) p₁ with h0 | h1 | hm1
      · exact absurd h0 hnz1
      · rcases jacobiSym.trichotomy (q : ℤ) p₂ with h0' | h1' | hm1'
        · exact absurd h0' hnz2
        · omega
        · simp [h1, hm1'] at hbit
      · rcases jacobiSym.trichotomy (q : ℤ) p₂ with h0' | h1' | hm1'
        · exact absurd h0' hnz2
        · simp [hm1, h1'] at hbit
        · omega
    have hm_lt : n / q < n := Nat.div_lt_self (by omega) hq_pr.one_lt
    have hm_eq := ih (n / q) hm_lt (hm_lt.le.trans hnL)
    have hmul : n = q * (n / q) := (Nat.mul_div_cancel' hq_dvd).symm
    conv_lhs => rw [hmul, Nat.cast_mul, jacobiSym.mul_left]
    conv_rhs => rw [hmul, Nat.cast_mul, jacobiSym.mul_left]
    rw [hq_eq, hm_eq]

private lemma legendreSum_eq_of_primeSignVec_eq {L p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hL₁ : L < p₁) (hp₂ : p₂.Prime) (hL₂ : L < p₂)
    (hvec : primeSignVec L p₁ = primeSignVec L p₂) :
    ∀ N ≤ L, legendreSum p₁ N = legendreSum p₂ N := by
  intro N hNL
  unfold legendreSum
  refine Finset.sum_congr rfl fun n hn => ?_
  exact jacobiSym_eq_of_primeSignVec_eq hp₁ hL₁ hp₂ hL₂ hvec n ((Finset.mem_Icc.mp hn).2.trans hNL)

/-- Any prime property `Pred` whose truth on odd primes $p > L$ depends only on
$(S_N(p))_{N \le L}$ has a well-defined asymptotic density over `oddPrimesLe x`. -/
theorem exists_tendsto_density_of_legendreSum_invariant (L : ℕ) (Pred : ℕ → Prop)
    [DecidablePred Pred]
    (hinv : ∀ p₁ p₂ : ℕ, p₁.Prime → Odd p₁ → L < p₁ → p₂.Prime → Odd p₂ → L < p₂ →
      (∀ N ≤ L, legendreSum p₁ N = legendreSum p₂ N) → (Pred p₁ ↔ Pred p₂)) :
    ∃ α : ℝ, 0 ≤ α ∧ Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter Pred).card : ℝ) / ((oddPrimesLe x).card : ℝ)) atTop (𝓝 α) := by
  classical
  let Good : Finset ({q // q ∈ primesLe L} → Bool) :=
    Finset.univ.filter fun σ => ∃ p : ℕ, p.Prime ∧ Odd p ∧ L < p ∧ primeSignVec L p = σ ∧ Pred p
  let α : ℝ := (Good.card : ℝ) * (1 / 2 : ℝ) ^ (primesLe L).card
  refine ⟨α, by positivity, ?_⟩
  have hpart : ∀ x : ℝ,
      ((oddPrimesLe x).filter fun p => L < p ∧ Pred p) =
        Good.biUnion fun σ => (oddPrimesLe x).filter (fun p => L < p ∧ primeSignVec L p = σ) := by
    intro x
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hp_mem, hLp, hP⟩
      rcases Finset.mem_filter.mp hp_mem with ⟨_, hp_pr, hp_odd⟩
      refine ⟨primeSignVec L p, ?_, hp_mem, hLp, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp_pr, hp_odd, hLp, rfl, hP⟩⟩
    · rintro ⟨σ, hσ_good, hp_mem, hLp, rfl⟩
      rcases Finset.mem_filter.mp hp_mem with ⟨_, hp_pr, hp_odd⟩
      obtain ⟨_, ⟨p₀, hp₀_pr, hp₀_odd, hLp₀, hvec, hPp₀⟩⟩ := Finset.mem_filter.mp hσ_good
      have hsums := legendreSum_eq_of_primeSignVec_eq hp₀_pr hLp₀ hp_pr hLp hvec
      exact ⟨hp_mem, hLp, (hinv p₀ p hp₀_pr hp₀_odd hLp₀ hp_pr hp_odd hLp hsums).mp hPp₀⟩
  have hgt_lim : Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => L < p ∧ Pred p)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ)) atTop (𝓝 α) := by
    have hsum := tendsto_finset_sum_atTop Good _ _ fun σ _ => tendsto_primeSignVec_density L σ
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.congr fun x => ?_
    rw [← Finset.sum_div]
    congr 1
    rw [hpart x, Finset.card_biUnion]
    · exact (Nat.cast_sum _ _).symm
    · intro σ₁ _ σ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2)
  have hle_zero : Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ)) atTop (𝓝 0) := by
    obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
    have hbound : Tendsto (fun x : ℝ => ((L : ℝ) + 1) * (2 * Real.log x / x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      simpa [mul_div_assoc] using (h1.const_mul 2).const_mul ((L : ℝ) + 1)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (max X_pnt 3)] with x hx
    have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpnt := hXpnt x ((le_max_left _ _).trans hx)
    have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) := lt_of_lt_of_le (by positivity) hpnt
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hpi_pos]
    have hsub : (oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p) ⊆ Finset.Icc 1 L := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hle, _⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1, by omega⟩
    have hcard : (((oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p)).card : ℝ) ≤ (L : ℝ) + 1 := by
      have h1 : ((oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p)).card ≤ (Finset.Icc 1 L).card :=
        Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact (Nat.cast_le.mpr h1).trans (by linarith)
    have hinv : 1 ≤ (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log x)).mp hpnt
      rw [div_mul_eq_mul_div, one_le_div hx_pos]
      linarith
    calc
      (((oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p)).card : ℝ)
        ≤ (L : ℝ) + 1 := hcard
      _ ≤ ((L : ℝ) + 1) * ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hinv
      _ = ((L : ℝ) + 1) * (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by ring
  have hsum := hgt_lim.add hle_zero
  rw [add_zero] at hsum
  refine hsum.congr fun x => ?_
  rw [← add_div]
  congr 1
  have hunion : (oddPrimesLe x).filter Pred =
      (oddPrimesLe x).filter (fun p => L < p ∧ Pred p) ∪
        (oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint ((oddPrimesLe x).filter (fun p => L < p ∧ Pred p))
      ((oddPrimesLe x).filter (fun p => ¬ L < p ∧ Pred p)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

/-! ### 3. Level-set densities for `f' ε` and `f ε` -/

/-- Level-set density existence for the first-passage threshold `f' ε p` (`Lemma 3.2` of `[TaZh25]`). -/
theorem exists_tendsto_level_f' {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ α : ℝ, Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => m < f' ε p)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ)) atTop (𝓝 α) := by
  obtain ⟨α, _, hlim⟩ :=
    exists_tendsto_density_of_legendreSum_invariant m (fun p => m < f' ε p)
      (fun p₁ p₂ hp₁ ho₁ hm₁ hp₂ ho₂ hm₂ hsums => by
        rw [lt_f'_iff hε hp₁ ho₁ m, lt_f'_iff hε hp₂ ho₂ m]
        exact forall₂_congr fun k hk => by rw [hsums k (Finset.mem_Icc.mp hk).2])
  exact ⟨α, hlim⟩

/-- Level-set density existence for the eventual threshold `f ε p` (`[El69]`). -/
theorem exists_tendsto_level_f {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ α : ℝ, Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => m < f ε p)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ)) atTop (𝓝 α) := by
  classical
  let E : ℕ → ℕ → Prop := fun K p =>
    ∃ N ∈ Finset.Icc m (max m (2 ^ K)), ε * (N : ℝ) ≤ (legendreSum p N : ℝ)
  have hE_lim : ∀ K : ℕ, ∃ β : ℝ, Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (E K)).card : ℝ) / ((oddPrimesLe x).card : ℝ)) atTop (𝓝 β) := by
    intro K
    obtain ⟨β, _, hβ⟩ :=
      exists_tendsto_density_of_legendreSum_invariant (max m (2 ^ K)) (E K)
        (fun p₁ p₂ _ _ _ _ _ _ hsums => by
          dsimp [E]
          exact exists_congr fun N => and_congr_right fun hN => by
            rw [hsums N (Finset.mem_Icc.mp hN).2])
    exact ⟨β, hβ⟩
  let β : ℕ → ℝ := fun K => (hE_lim K).choose
  have hβ_spec : ∀ K : ℕ, Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (E K)).card : ℝ) / ((oddPrimesLe x).card : ℝ)) atTop (𝓝 (β K)) :=
    fun K => (hE_lim K).choose_spec
  -- Pointwise comparison between `m < f ε p` and `E K p`:
  have hdiff_tail : ∀ (K : ℕ) (x : ℝ),
      0 ≤ (((oddPrimesLe x).filter (fun p => m < f ε p)).card : ℝ) / ((oddPrimesLe x).card : ℝ) -
          (((oddPrimesLe x).filter (E K)).card : ℝ) / ((oddPrimesLe x).card : ℝ) ∧
        (((oddPrimesLe x).filter (fun p => m < f ε p)).card : ℝ) / ((oddPrimesLe x).card : ℝ) -
          (((oddPrimesLe x).filter (E K)).card : ℝ) / ((oddPrimesLe x).card : ℝ) ≤
          (∑ p ∈ (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p), (f ε p : ℝ)) /
            ((oddPrimesLe x).card : ℝ) := by
    intro K x
    set A := (oddPrimesLe x).filter (fun p => m < f ε p)
    set B := (oddPrimesLe x).filter (E K)
    have hBA : B ⊆ A := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, ⟨N, hNI, hbad⟩⟩
      rcases Finset.mem_filter.mp hp_mem with ⟨_, hp_pr, hp_odd⟩
      exact Finset.mem_filter.mpr
        ⟨hp_mem, (lt_f_iff hε hp_pr hp_odd m).mpr ⟨N, (Finset.mem_Icc.mp hNI).1, hbad⟩⟩
    have hsdiff : A \ B ⊆ (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p) := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpA, hp_notB⟩
      rcases Finset.mem_filter.mp hpA with ⟨hp_mem, hmf⟩
      rcases Finset.mem_filter.mp hp_mem with ⟨_, hp_pr, hp_odd⟩
      obtain ⟨N, hNm, hbad⟩ := (lt_f_iff hε hp_pr hp_odd m).mp hmf
      have hN_gt : max m (2 ^ K) < N := by
        by_contra hle
        push Not at hle
        exact hp_notB (Finset.mem_filter.mpr ⟨hp_mem, ⟨N, Finset.mem_Icc.mpr ⟨hNm, hle⟩, hbad⟩⟩)
      have hN_lt_f : N < f ε p := (lt_f_iff hε hp_pr hp_odd N).mpr ⟨N, le_rfl, hbad⟩
      have h2K_le : 2 ^ K ≤ max m (2 ^ K) := le_max_right _ _
      exact Finset.mem_filter.mpr ⟨hp_mem, by omega⟩
    rw [← sub_div]
    have hcard_sub : (A.card : ℝ) - (B.card : ℝ) = ((A \ B).card : ℝ) := by
      have h1 : (A \ B) ∪ B = A := Finset.sdiff_union_of_subset hBA
      have h2 : Disjoint (A \ B) B := Finset.sdiff_disjoint
      have hc := Finset.card_union_of_disjoint h2
      rw [h1] at hc
      have hcr : ((A \ B).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hc.symm
      linarith
    rw [hcard_sub]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      ((A \ B).card : ℝ) ≤ (((oddPrimesLe x).filter (fun p => 2 ^ K < f ε p)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsdiff
      _ = ∑ _p ∈ (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p), (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p), (f ε p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : 2 ^ K < f ε p := (Finset.mem_filter.mp hp).2
          have : 1 ≤ f ε p := lt_of_le_of_lt Nat.one_le_two_pow hgt |> le_of_lt
          exact_mod_cast this
  -- `β` is Cauchy by `exists_tail_f_small`, hence converges to some `α : ℝ`:
  have hcauchy : CauchySeq β := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := exists_tail_f_small hε (δ := δ / 5) (by positivity)
    refine ⟨K₀, fun K₁ hK₁ K₂ hK₂ => ?_⟩
    have ev1 := hK₀ K₁ hK₁
    have ev2 := hK₀ K₂ hK₂
    have ev3 := (Metric.tendsto_nhds.mp (hβ_spec K₁)) (δ / 5) (by positivity)
    have ev4 := (Metric.tendsto_nhds.mp (hβ_spec K₂)) (δ / 5) (by positivity)
    obtain ⟨x, ⟨⟨ht1, ht2⟩, hb1, hb2⟩⟩ := ((ev1.and ev2).and (ev3.and ev4)).exists
    rw [Real.dist_eq] at hb1 hb2 ⊢
    obtain ⟨hd1_lo, hd1_hi⟩ := hdiff_tail K₁ x
    obtain ⟨hd2_lo, hd2_hi⟩ := hdiff_tail K₂ x
    have h1 := hd1_hi.trans ht1
    have h2 := hd2_hi.trans ht2
    rw [abs_lt] at hb1 hb2 ⊢
    constructor <;> linarith
  obtain ⟨α, hα_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨α, Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_tail_f_small hε (δ := δ / 4) (by positivity)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hα_lim) (δ / 4) (by positivity))
  let K := max K₀ K₁
  have hβK : dist (β K) α < δ / 4 := hK₁ K (le_max_right _ _)
  rw [Real.dist_eq] at hβK
  filter_upwards [hK₀ K (le_max_left _ _),
    (Metric.tendsto_nhds.mp (hβ_spec K)) (δ / 4) (by positivity)] with x htail hβx
  rw [Real.dist_eq] at hβx ⊢
  obtain ⟨hd_lo, hd_hi⟩ := hdiff_tail K x
  have hd_le := hd_hi.trans htail
  rw [abs_lt] at hβK hβx ⊢
  constructor <;> linarith

/-! ### 4. Shared truncation-to-asymptotic theorem and main Erdős #981 results -/

private lemma min_eq_sum_range_lt (n M : ℕ) :
    ((min n M : ℕ) : ℝ) = ∑ m ∈ Finset.range M, if m < n then (1 : ℝ) else 0 := by
  have hnat : min n M = ∑ m ∈ Finset.range M, if m < n then 1 else 0 := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      split_ifs <;> omega
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-- General mean-value theorem for any prime statistic $1 \le g(p) \le f_\varepsilon(p)$ whose
level sets $\{p : m < g(p)\}$ each possess an asymptotic prime density. -/
theorem exists_tendsto_sum_primesBelow {ε : ℝ} (hε : 0 < ε) (g : ℕ → ℕ)
    (hg_lo : ∀ {p : ℕ}, p.Prime → Odd p → 1 ≤ g p)
    (hg_hi : ∀ {p : ℕ}, p.Prime → Odd p → g p ≤ f ε p)
    (hlevel : ∀ m : ℕ, ∃ α : ℝ, Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => m < g p)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ)) atTop (𝓝 α)) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ => (∑ p : Nat.primesBelow ⌈x⌉₊, g p) * Real.log x / x) atTop (𝓝 c) := by
  let α : ℕ → ℝ := fun m => (hlevel m).choose
  have hα_spec : ∀ m : ℕ, Tendsto (fun x : ℝ =>
      (((oddPrimesLe x).filter (fun p => m < g p)).card : ℝ) /
        ((oddPrimesLe x).card : ℝ)) atTop (𝓝 (α m)) := fun m => (hlevel m).choose_spec
  let T : ℕ → ℝ → ℝ := fun K x =>
    (∑ p ∈ oddPrimesLe x, ((min (g p) (2 ^ K) : ℕ) : ℝ)) / ((oddPrimesLe x).card : ℝ)
  let μ : ℕ → ℝ := fun K => ∑ m ∈ Finset.range (2 ^ K), α m
  -- 1. Truncated averages `T K x → μ K` as `x → ∞`:
  have hT_lim : ∀ K : ℕ, Tendsto (T K) atTop (𝓝 (μ K)) := by
    intro K
    have hsum := tendsto_finset_sum_atTop (Finset.range (2 ^ K)) _ _ fun m _ => hα_spec m
    refine hsum.congr fun x => ?_
    dsimp [T]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [min_eq_sum_range_lt _ (2 ^ K)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- 2. Every `μ K ≥ 1`:
  have hμ_ge1 : ∀ K : ℕ, 1 ≤ μ K := by
    intro K
    obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
    refine ge_of_tendsto (hT_lim K) ?_
    filter_upwards [eventually_ge_atTop (max X_pnt 3)] with x hx
    have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) :=
      lt_of_lt_of_le (by positivity) (hXpnt x ((le_max_left _ _).trans hx))
    dsimp [T]
    rw [one_le_div hpi_pos]
    calc
      ((oddPrimesLe x).card : ℝ) = ∑ _p ∈ oddPrimesLe x, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ oddPrimesLe x, ((min (g p) (2 ^ K) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨_, hp_pr, hp_odd⟩
          have h1 : 1 ≤ min (g p) (2 ^ K) := le_min (hg_lo hp_pr hp_odd) Nat.one_le_two_pow
          exact_mod_cast h1
  -- 3. Uniform remainder bound `0 ≤ M x - T K x ≤ tail_f K x`:
  let M : ℝ → ℝ := fun x => (∑ p ∈ oddPrimesLe x, (g p : ℝ)) / ((oddPrimesLe x).card : ℝ)
  have hrem : ∀ (K : ℕ) (x : ℝ),
      0 ≤ M x - T K x ∧
        M x - T K x ≤
          (∑ p ∈ (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p), (f ε p : ℝ)) /
            ((oddPrimesLe x).card : ℝ) := by
    intro K x
    dsimp [M, T]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have hterm_nn : ∀ p ∈ oddPrimesLe x, 0 ≤ (g p : ℝ) - ((min (g p) (2 ^ K) : ℕ) : ℝ) := fun p _ => by
      have : min (g p) (2 ^ K) ≤ g p := min_le_left _ _
      have : ((min (g p) (2 ^ K) : ℕ) : ℝ) ≤ (g p : ℝ) := by exact_mod_cast this
      linarith
    refine ⟨div_nonneg (Finset.sum_nonneg hterm_nn) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hp_pr, hp_odd⟩
    have hgf : g p ≤ f ε p := hg_hi hp_pr hp_odd
    by_cases hgt : 2 ^ K < f ε p
    · simp only [hgt, ↓reduceIte]
      have h1 : (g p : ℝ) ≤ (f ε p : ℝ) := by exact_mod_cast hgf
      have h2 : (0 : ℝ) ≤ ((min (g p) (2 ^ K) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [hgt, ↓reduceIte]
      have hg_le : g p ≤ 2 ^ K := by omega
      rw [Nat.min_eq_left hg_le, sub_self]
  -- 4. `(μ K)` is Cauchy, converges to `c ≥ 1 > 0`, and `M x → c`:
  have hcauchy : CauchySeq μ := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := exists_tail_f_small hε (δ := δ / 5) (by positivity)
    refine ⟨K₀, fun K₁ hK₁ K₂ hK₂ => ?_⟩
    have ev1 := hK₀ K₁ hK₁
    have ev2 := hK₀ K₂ hK₂
    have ev3 := (Metric.tendsto_nhds.mp (hT_lim K₁)) (δ / 5) (by positivity)
    have ev4 := (Metric.tendsto_nhds.mp (hT_lim K₂)) (δ / 5) (by positivity)
    obtain ⟨x, ⟨⟨ht1, ht2⟩, hb1, hb2⟩⟩ := ((ev1.and ev2).and (ev3.and ev4)).exists
    rw [Real.dist_eq] at hb1 hb2 ⊢
    obtain ⟨hr1_lo, hr1_hi⟩ := hrem K₁ x
    obtain ⟨hr2_lo, hr2_hi⟩ := hrem K₂ x
    have h1 := hr1_hi.trans ht1
    have h2 := hr2_hi.trans ht2
    rw [abs_lt] at hb1 hb2 ⊢
    constructor <;> linarith
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hc_ge1 : 1 ≤ c := ge_of_tendsto' hc_lim hμ_ge1
  have hM_lim : Tendsto M atTop (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨K₀, hK₀⟩ := exists_tail_f_small hε (δ := δ / 4) (by positivity)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hc_lim) (δ / 4) (by positivity))
    let K := max K₀ K₁
    have hμc : dist (μ K) c < δ / 4 := hK₁ K (le_max_right _ _)
    rw [Real.dist_eq] at hμc
    filter_upwards [hK₀ K (le_max_left _ _),
      (Metric.tendsto_nhds.mp (hT_lim K)) (δ / 4) (by positivity)] with x htail hTx
    rw [Real.dist_eq] at hTx ⊢
    obtain ⟨hr_lo, hr_hi⟩ := hrem K x
    have hr_le := hr_hi.trans htail
    rw [abs_lt] at hμc hTx ⊢
    constructor <;> linarith
  -- 5. Multiply by `π_odd(x) * log x / x → 1`:
  have hodd_sum_lim : Tendsto (fun x : ℝ =>
      (∑ p ∈ oddPrimesLe x, (g p : ℝ)) * Real.log x / x) atTop (𝓝 c) := by
    have hprod := hM_lim.mul tendsto_oddPrimesLe_mul_log_div_atTop
    rw [mul_one] at hprod
    obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max X_pnt 3)] with x hx
    have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) :=
      lt_of_lt_of_le (by positivity) (hXpnt x ((le_max_left _ _).trans hx))
    dsimp [M]
    field_simp
  -- 6. Bridge from `oddPrimesLe x` to `Nat.primesBelow ⌈x⌉₊`:
  refine ⟨c, by linarith, ?_⟩
  have hdiff_lim : Tendsto (fun x : ℝ =>
      ((∑ p ∈ Nat.primesBelow ⌈x⌉₊, (g p : ℝ)) - ∑ p ∈ oddPrimesLe x, (g p : ℝ)) *
        Real.log x / x) atTop (𝓝 0) := by
    obtain ⟨X_B, hX_B_ge3, hburg⟩ := exists_burgess_uniform_cutoff hε
    have herr_ub : Tendsto (fun x : ℝ =>
        ((g 2 : ℝ) + 2) * (Real.log x / x) + Real.log x / x ^ (74 / 100 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (74 / 100 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (r := 74 / 100) (by norm_num)).tendsto_div_nhds_zero
      simpa using (h1.const_mul ((g 2 : ℝ) + 2)).add h2
    refine squeeze_zero_norm' ?_ herr_ub
    filter_upwards [eventually_ge_atTop (max X_B 4)] with x hx
    have hxB : X_B ≤ x := (le_max_left _ _).trans hx
    have hx4 : (4 : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    set A : Finset ℕ := Nat.primesBelow ⌈x⌉₊
    set B : Finset ℕ := oddPrimesLe x
    -- `A \ B ⊆ {2}`:
    have hAB_sub : A \ B ⊆ {2} := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpA, hp_notB⟩
      rcases Nat.mem_primesBelow.mp hpA with ⟨hp_lt_ceil, hp_pr⟩
      have hp_lt_x : (p : ℝ) < x := Nat.lt_ceil.mp hp_lt_ceil
      have hp_le_fl : p ≤ ⌊x⌋₊ := Nat.le_floor hp_lt_x.le
      rcases hp_pr.eq_two_or_odd' with rfl | hodd
      · exact Finset.mem_singleton_self 2
      · exfalso
        exact hp_notB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hp_le_fl⟩, hp_pr, hodd⟩)
    -- `B \ A ⊆ {⌊x⌋₊}`:
    have hBA_sub : B \ A ⊆ {⌊x⌋₊} := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpB, hp_notA⟩
      rcases Finset.mem_filter.mp hpB with ⟨hp_Icc, hp_pr, _⟩
      have hp_le_fl : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hp_Icc).2
      have hp_ge_ceil : ⌈x⌉₊ ≤ p := by
        by_contra hlt
        push Not at hlt
        exact hp_notA (Nat.mem_primesBelow.mpr ⟨hlt, hp_pr⟩)
      have hx_le_p : x ≤ (p : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hp_ge_ceil)
      have hp_le_x : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le hx_pos.le)
      have heq : (p : ℝ) = x := le_antisymm hp_le_x hx_le_p
      have hfl_eq : p = ⌊x⌋₊ := by rw [← heq, Nat.floor_natCast]
      exact Finset.mem_singleton.mpr hfl_eq
    -- Pointwise Burgess upper bound `g p ≤ x^(26/100) + 2` for every `p ∈ B`:
    have hg_B_le : ∀ p ∈ B, (g p : ℝ) ≤ x ^ (26 / 100 : ℝ) + 2 := by
      intro p hpB
      rcases Finset.mem_filter.mp hpB with ⟨_, hp_pr, hp_odd⟩
      let ℓ₀ : ℕ := ⌊x ^ (26 / 100 : ℝ)⌋₊ + 1
      have h_all : ∀ N ≥ ℓ₀, Erdos981Property ε p N := by
        intro N hN
        rw [erdos981Property_iff_legendreSum hp_pr.two_le N]
        have hℓ₀_gt : x ^ (26 / 100 : ℝ) < (ℓ₀ : ℝ) := by
          dsimp [ℓ₀]; push_cast; exact Nat.lt_floor_add_one _
        have hN_ge : x ^ (26 / 100 : ℝ) ≤ (N : ℝ) :=
          hℓ₀_gt.le.trans (by exact_mod_cast hN)
        have hb := hburg hxB p hpB N hN_ge
        have habs := le_abs_self (legendreSum p N : ℝ)
        have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
        nlinarith
      have hf_le : f ε p ≤ ℓ₀ := Nat.sInf_le h_all
      have hg_le_ℓ₀ : (g p : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast (hg_hi hp_pr hp_odd).trans hf_le
      have hℓ₀_le : (ℓ₀ : ℝ) ≤ x ^ (26 / 100 : ℝ) + 2 := by
        dsimp [ℓ₀]; push_cast
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ x ^ (26 / 100 : ℝ))]
      exact hg_le_ℓ₀.trans hℓ₀_le
    -- Combine `A \ B` and `B \ A`:
    have hsum_diff : |(∑ p ∈ A, (g p : ℝ)) - ∑ p ∈ B, (g p : ℝ)| ≤
        (g 2 : ℝ) + x ^ (26 / 100 : ℝ) + 2 := by
      have hA_split : ∑ p ∈ A, (g p : ℝ) = (∑ p ∈ A \ B, (g p : ℝ)) + ∑ p ∈ A ∩ B, (g p : ℝ) := by
        have hu : (A \ B) ∪ (A ∩ B) = A := by ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hd : Disjoint (A \ B) (A ∩ B) := by rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [← Finset.sum_union hd, hu]
      have hB_split : ∑ p ∈ B, (g p : ℝ) = (∑ p ∈ B \ A, (g p : ℝ)) + ∑ p ∈ A ∩ B, (g p : ℝ) := by
        have hu : (B \ A) ∪ (A ∩ B) = B := by ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hd : Disjoint (B \ A) (A ∩ B) := by rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [← Finset.sum_union hd, hu]
      have hsub_eq : (∑ p ∈ A, (g p : ℝ)) - ∑ p ∈ B, (g p : ℝ) =
          (∑ p ∈ A \ B, (g p : ℝ)) - ∑ p ∈ B \ A, (g p : ℝ) := by linarith
      rw [hsub_eq]
      have hs1_nn : 0 ≤ ∑ p ∈ A \ B, (g p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hs2_nn : 0 ≤ ∑ p ∈ B \ A, (g p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hs1_le : ∑ p ∈ A \ B, (g p : ℝ) ≤ (g 2 : ℝ) := by
        calc
          ∑ p ∈ A \ B, (g p : ℝ) ≤ ∑ p ∈ ({2} : Finset ℕ), (g p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hAB_sub fun _ _ _ => Nat.cast_nonneg _
          _ = (g 2 : ℝ) := by simp
      have hs2_le : ∑ p ∈ B \ A, (g p : ℝ) ≤ x ^ (26 / 100 : ℝ) + 2 := by
        calc
          ∑ p ∈ B \ A, (g p : ℝ)
            ≤ ∑ _p ∈ B \ A, (x ^ (26 / 100 : ℝ) + 2) :=
              Finset.sum_le_sum fun p hp => hg_B_le p (Finset.mem_sdiff.mp hp).1
          _ = ((B \ A).card : ℝ) * (x ^ (26 / 100 : ℝ) + 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (x ^ (26 / 100 : ℝ) + 2) := by
              have hc1 : (B \ A).card ≤ 1 := (Finset.card_le_card hBA_sub).trans (by simp)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (by positivity)
          _ = x ^ (26 / 100 : ℝ) + 2 := one_mul _
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlog_pos, abs_of_pos hx_pos]
    have hx_split : x ^ (26 / 100 : ℝ) / x = 1 / x ^ (74 / 100 : ℝ) := by
      rw [div_eq_div_iff hx_pos.ne' (by positivity), one_mul, ← Real.rpow_add hx_pos]
      norm_num
    calc
      |(∑ p ∈ A, (g p : ℝ)) - ∑ p ∈ B, (g p : ℝ)| * Real.log x / x
        ≤ ((g 2 : ℝ) + x ^ (26 / 100 : ℝ) + 2) * Real.log x / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_diff hlog_pos.le) hx_pos.le
      _ = ((g 2 : ℝ) + 2) * (Real.log x / x) + Real.log x * (x ^ (26 / 100 : ℝ) / x) := by ring
      _ = ((g 2 : ℝ) + 2) * (Real.log x / x) + Real.log x / x ^ (74 / 100 : ℝ) := by
          rw [hx_split, mul_one_div]
  have htot := hodd_sum_lim.add hdiff_lim
  rw [add_zero] at htot
  refine htot.congr fun x => ?_
  have hcast : ((∑ p : Nat.primesBelow ⌈x⌉₊, g p : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (g p : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_coe_sort (Nat.primesBelow ⌈x⌉₊) (fun p => (g p : ℝ))
  rw [hcast]
  ring

/-- **Tang–Zhang Theorem (`arXiv:2512.24631`, `[TaZh25]`)**:
Asymptotic average of the first-passage balance threshold $f'_\varepsilon(p)$ over primes $p < x$. -/
theorem erdos_981_first_time (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, f' ε p) * log x / x) atTop (𝓝 c) :=
  exists_tendsto_sum_primesBelow hε (f' ε)
    (fun hp hodd => one_le_f' hε hp hodd)
    (fun hp hodd => f'_le_f hε hp hodd)
    (exists_tendsto_level_f' hε)

/-- **Elliott's Theorem (`Indag. Math. 31 (1969)`, `[El69]`)**:
Asymptotic average of the eventual balance threshold $f_\varepsilon(p)$ over primes $p < x$. -/
theorem erdos_981 (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, f ε p) * log x / x) atTop (𝓝 c) :=
  exists_tendsto_sum_primesBelow hε (f ε)
    (fun hp hodd => one_le_f hε hp hodd)
    (fun _ _ => le_rfl)
    (exists_tendsto_level_f hε)

end JSP000814

/-! ### Exact `FormalConjectures/ErdosProblems/981.lean` namespace and theorem interface -/

namespace Erdos981

/-- Balance predicate $\sum_{n \le N} \left(\frac{n}{p}\right) < \varepsilon N$, identical to
`FormalConjectures/ErdosProblems/981.lean`. -/
def Erdos981Property (ε : ℝ) (p : ℕ) (N : ℕ) : Prop :=
  (∑ n ≤ N, jacobiSym n p) < ε * N

/-- Eventual threshold $f_\varepsilon(p)$ (`[El69]`). -/
noncomputable def f (ε : ℝ) (p : ℕ) : ℕ :=
  sInf { m | ∀ N ≥ m, Erdos981Property ε p N }

/-- First-passage threshold $f'_\varepsilon(p)$ (`[TaZh25]`). -/
noncomputable def f' (ε : ℝ) (p : ℕ) : ℕ :=
  sInf { m | Erdos981Property ε p m }

/-- Elliott `[El69]`: $\sum_{p < x} f_\varepsilon(p) \sim c_\varepsilon \frac{x}{\log x}$. -/
theorem erdos_981 (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, f ε p) * log x / x) atTop (𝓝 c) :=
  JSP000814.erdos_981 ε hε

/-- Tang and Zhang `[TaZh25]`: $\sum_{p < x} f'_\varepsilon(p) \sim c'_\varepsilon \frac{x}{\log x}$. -/
theorem erdos_981.variants.first_time (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊, f' ε p) * log x / x) atTop (𝓝 c) :=
  JSP000814.erdos_981_first_time ε hε

/-- info: 'Erdos981.erdos_981' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_981

/-- info: 'Erdos981.erdos_981.variants.first_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_981.variants.first_time

end Erdos981
