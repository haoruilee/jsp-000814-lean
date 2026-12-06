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
import JSP000814

/-!
# Independent Semantic Bridge for JSP-000814 (`[TaZh25]` & `[El69]`)

Verifies without modifying any file of proof commit `07fe69184e578dd34708b0a401f968349eb13534` that:
1. `Erdos981.erdos_981.variants.first_time` and `Erdos981.erdos_981` match the verbatim definitions
   and theorem statements of `FormalConjectures/ErdosProblems/981.lean` (`rfl`).
2. Both theorems also imply—with the **exact same positive asymptotic constants** $c'_\varepsilon, c_\varepsilon > 0$—the
   classical odd-prime $p \le x$ formulations stated directly in terms of Mathlib's `legendreSym p n`
   and explicit $\ell \ge 1$ domain bounds in Tang–Zhang (`arXiv:2512.24631`, Theorem 1.1) and
   Elliott (`Indag. Math. 31 (1969)`, Conjecture 1.1 / Theorem).
-/

namespace JSP000814Audit

open Asymptotics Finset Filter Real
open scoped Topology

/-- Classical partial sum $\sum_{1 \le n \le \ell} \left(\frac{n}{p}\right)$ using `legendreSym`. -/
def classicalLegendreSum (p : ℕ) [Fact p.Prime] (ℓ : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 ℓ, legendreSym p (n : ℤ)

/-- Classical first-passage time $f'_\varepsilon(p) = \min\{\ell \ge 1 : S_\ell(p) < \varepsilon \ell\}$
for an odd prime $p$, written verbatim after Tang and Zhang (`[TaZh25]`, Eq. (1.2)). -/
noncomputable def classicalFirstPassage (ε : ℝ) (p : ℕ) [Fact p.Prime] : ℕ :=
  sInf { ℓ : ℕ | 1 ≤ ℓ ∧ (classicalLegendreSum p ℓ : ℝ) < ε * (ℓ : ℝ) }

/-- Classical eventual threshold $F_\varepsilon(p) = \min\{m \ge 1 : \forall \ell \ge m,\ S_\ell(p) < \varepsilon \ell\}$
for an odd prime $p$, written verbatim after Elliott (`[El69]`) and `[TaZh25]`, Conjecture 1.1. -/
noncomputable def classicalEventual (ε : ℝ) (p : ℕ) [Fact p.Prime] : ℕ :=
  sInf { m : ℕ | 1 ≤ m ∧ ∀ ℓ ≥ m, (classicalLegendreSum p ℓ : ℝ) < ε * (ℓ : ℝ) }

theorem classicalLegendreSum_eq (p : ℕ) [hp : Fact p.Prime] (ℓ : ℕ) :
    classicalLegendreSum p ℓ = JSP000814.legendreSum p ℓ := by
  unfold classicalLegendreSum JSP000814.legendreSum
  refine Finset.sum_congr rfl fun n _ => ?_
  exact jacobiSym.legendreSym.to_jacobiSym p (n : ℤ)

theorem classicalFirstPassage_eq_f' (ε : ℝ) (p : ℕ) [hp : Fact p.Prime] :
    classicalFirstPassage ε p = Erdos981.f' ε p := by
  unfold classicalFirstPassage Erdos981.f'
  congr 1
  ext ℓ
  simp only [Set.mem_ofPred_eq]
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · constructor
    · rintro ⟨h1, _⟩; omega
    · intro h0; exact (JSP000814.not_erdos981Property_zero hp.out.two_le h0).elim
  · have h1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    simp only [h1, true_and, classicalLegendreSum_eq]
    exact (JSP000814.erdos981Property_iff_legendreSum (ε := ε) hp.out.two_le ℓ).symm

theorem classicalEventual_eq_f (ε : ℝ) (p : ℕ) [hp : Fact p.Prime] :
    classicalEventual ε p = Erdos981.f ε p := by
  unfold classicalEventual Erdos981.f
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  rcases eq_or_ne m 0 with rfl | hm0
  · constructor
    · rintro ⟨h1, _⟩; omega
    · intro hall; exact (JSP000814.not_erdos981Property_zero hp.out.two_le (hall 0 le_rfl)).elim
  · have h1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    simp only [h1, true_and]
    refine forall₂_congr fun ℓ _ => ?_
    rw [classicalLegendreSum_eq]
    exact (JSP000814.erdos981Property_iff_legendreSum (ε := ε) hp.out.two_le ℓ).symm

private lemma tendsto_oddPrimesLe_iff_primesBelow {ε : ℝ} (hε : 0 < ε) (g : ℕ → ℕ)
    (hg_hi : ∀ {p : ℕ}, p.Prime → Odd p → g p ≤ JSP000814.f ε p) {c : ℝ}
    (hlim : Tendsto (fun x : ℝ => (∑ p : Nat.primesBelow ⌈x⌉₊, g p) * Real.log x / x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => (∑ p ∈ JSP000814.oddPrimesLe x, (g p : ℝ)) * Real.log x / x) atTop (𝓝 c) := by
  obtain ⟨X_B, _, hburg⟩ := JSP000814.exists_burgess_uniform_cutoff hε
  have hdiff : Tendsto (fun x : ℝ =>
      ((∑ p ∈ JSP000814.oddPrimesLe x, (g p : ℝ)) - ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (g p : ℝ)) *
        Real.log x / x) atTop (𝓝 0) := by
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
    set B : Finset ℕ := JSP000814.oddPrimesLe x
    have hAB_sub : A \ B ⊆ {2} := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpA, hp_notB⟩
      rcases Nat.mem_primesBelow.mp hpA with ⟨hp_lt_ceil, hp_pr⟩
      have hp_le_fl : p ≤ ⌊x⌋₊ := Nat.le_floor (Nat.lt_ceil.mp hp_lt_ceil).le
      rcases hp_pr.eq_two_or_odd' with rfl | hodd
      · exact Finset.mem_singleton_self 2
      · exfalso
        exact hp_notB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hp_le_fl⟩, hp_pr, hodd⟩)
    have hBA_sub : B \ A ⊆ {⌊x⌋₊} := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpB, hp_notA⟩
      rcases Finset.mem_filter.mp hpB with ⟨hp_Icc, hp_pr, _⟩
      have hp_le_fl : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hp_Icc).2
      have hp_ge_ceil : ⌈x⌉₊ ≤ p := by
        by_contra hlt; push Not at hlt
        exact hp_notA (Nat.mem_primesBelow.mpr ⟨hlt, hp_pr⟩)
      have hx_le_p : x ≤ (p : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hp_ge_ceil)
      have hp_le_x : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le hx_pos.le)
      have heq : (p : ℝ) = x := le_antisymm hp_le_x hx_le_p
      exact Finset.mem_singleton.mpr (by rw [← heq, Nat.floor_natCast])
    have hg_B_le : ∀ p ∈ B, (g p : ℝ) ≤ x ^ (26 / 100 : ℝ) + 2 := by
      intro p hpB
      rcases Finset.mem_filter.mp hpB with ⟨_, hp_pr, hp_odd⟩
      let ℓ₀ : ℕ := ⌊x ^ (26 / 100 : ℝ)⌋₊ + 1
      have h_all : ∀ N ≥ ℓ₀, JSP000814.Erdos981Property ε p N := by
        intro N hN
        rw [JSP000814.erdos981Property_iff_legendreSum hp_pr.two_le N]
        have hℓ₀_gt : x ^ (26 / 100 : ℝ) < (ℓ₀ : ℝ) := by dsimp [ℓ₀]; push_cast; exact Nat.lt_floor_add_one _
        have hN_ge : x ^ (26 / 100 : ℝ) ≤ (N : ℝ) := hℓ₀_gt.le.trans (by exact_mod_cast hN)
        have hb := hburg hxB p hpB N hN_ge
        have habs := le_abs_self (JSP000814.legendreSum p N : ℝ)
        have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
        nlinarith
      have hf_le : JSP000814.f ε p ≤ ℓ₀ := Nat.sInf_le h_all
      have hg_le_ℓ₀ : (g p : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast (hg_hi hp_pr hp_odd).trans hf_le
      have hℓ₀_le : (ℓ₀ : ℝ) ≤ x ^ (26 / 100 : ℝ) + 2 := by
        dsimp [ℓ₀]; push_cast
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ x ^ (26 / 100 : ℝ))]
      exact hg_le_ℓ₀.trans hℓ₀_le
    have hsum_diff : |(∑ p ∈ B, (g p : ℝ)) - ∑ p ∈ A, (g p : ℝ)| ≤
        (g 2 : ℝ) + x ^ (26 / 100 : ℝ) + 2 := by
      have hA_split : ∑ p ∈ A, (g p : ℝ) = (∑ p ∈ A \ B, (g p : ℝ)) + ∑ p ∈ A ∩ B, (g p : ℝ) := by
        have hu : (A \ B) ∪ (A ∩ B) = A := by ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hd : Disjoint (A \ B) (A ∩ B) := by rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [← Finset.sum_union hd, hu]
      have hB_split : ∑ p ∈ B, (g p : ℝ) = (∑ p ∈ B \ A, (g p : ℝ)) + ∑ p ∈ A ∩ B, (g p : ℝ) := by
        have hu : (B \ A) ∪ (A ∩ B) = B := by ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hd : Disjoint (B \ A) (A ∩ B) := by rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [← Finset.sum_union hd, hu]
      have hs1_nn : 0 ≤ ∑ p ∈ A \ B, (g p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hs2_nn : 0 ≤ ∑ p ∈ B \ A, (g p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hs1_le : ∑ p ∈ A \ B, (g p : ℝ) ≤ (g 2 : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hAB_sub fun _ _ _ => Nat.cast_nonneg _).trans (by simp)
      have hs2_le : ∑ p ∈ B \ A, (g p : ℝ) ≤ x ^ (26 / 100 : ℝ) + 2 := by
        calc
          ∑ p ∈ B \ A, (g p : ℝ) ≤ ∑ _p ∈ B \ A, (x ^ (26 / 100 : ℝ) + 2) :=
            Finset.sum_le_sum fun p hp => hg_B_le p (Finset.mem_sdiff.mp hp).1
          _ = ((B \ A).card : ℝ) * (x ^ (26 / 100 : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (x ^ (26 / 100 : ℝ) + 2) := by
            have hc1 : (B \ A).card ≤ 1 := (Finset.card_le_card hBA_sub).trans (by simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (by positivity)
          _ = x ^ (26 / 100 : ℝ) + 2 := one_mul _
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlog_pos, abs_of_pos hx_pos]
    have hx_split : x ^ (26 / 100 : ℝ) / x = 1 / x ^ (74 / 100 : ℝ) := by
      rw [div_eq_div_iff hx_pos.ne' (by positivity), one_mul, ← Real.rpow_add hx_pos]
      norm_num
    calc
      |(∑ p ∈ B, (g p : ℝ)) - ∑ p ∈ A, (g p : ℝ)| * Real.log x / x
        ≤ ((g 2 : ℝ) + x ^ (26 / 100 : ℝ) + 2) * Real.log x / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_diff hlog_pos.le) hx_pos.le
      _ = ((g 2 : ℝ) + 2) * (Real.log x / x) + Real.log x * (x ^ (26 / 100 : ℝ) / x) := by ring
      _ = ((g 2 : ℝ) + 2) * (Real.log x / x) + Real.log x / x ^ (74 / 100 : ℝ) := by
          rw [hx_split, mul_one_div]
  have htot := hlim.add hdiff
  rw [add_zero] at htot
  refine htot.congr fun x => ?_
  have hcast : ((∑ p : Nat.primesBelow ⌈x⌉₊, g p : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesBelow ⌈x⌉₊, (g p : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_coe_sort (Nat.primesBelow ⌈x⌉₊) (fun p => (g p : ℝ))
  rw [hcast]
  ring

lemma prime_of_mem_oddPrimesLe {x : ℝ} {p : ℕ} (hp : p ∈ JSP000814.oddPrimesLe x) : p.Prime := by
  unfold JSP000814.oddPrimesLe at hp
  exact (Finset.mem_filter.mp hp).2.1

/-- **Classical Tang–Zhang Theorem 1.1 (`[TaZh25]`, Eq. (1.3))**:
Sum over odd primes $p \le x$ of `classicalFirstPassage ε p` (defined using `legendreSym p n`
and `1 ≤ ℓ`) is asymptotic to $c'_\varepsilon \frac{x}{\log x}$ with $c'_\varepsilon > 0$. -/
theorem tang_zhang_classical_odd_primes_le (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ =>
      (∑ p ∈ (JSP000814.oddPrimesLe x).attach,
        (@classicalFirstPassage ε p.1 ⟨prime_of_mem_oddPrimesLe p.2⟩ : ℝ)) *
        Real.log x / x) atTop (𝓝 c) := by
  obtain ⟨c, hc_pos, hlim⟩ := Erdos981.erdos_981.variants.first_time ε hε
  refine ⟨c, hc_pos, ?_⟩
  have hodd := tendsto_oddPrimesLe_iff_primesBelow hε (Erdos981.f' ε)
    (fun hp hodd => JSP000814.f'_le_f hε hp hodd) hlim
  refine hodd.congr fun x => ?_
  have hsum : ∑ p ∈ (JSP000814.oddPrimesLe x).attach,
      (@classicalFirstPassage ε p.1 ⟨prime_of_mem_oddPrimesLe p.2⟩ : ℝ) =
      ∑ p ∈ JSP000814.oddPrimesLe x, (Erdos981.f' ε p : ℝ) := by
    calc
      ∑ p ∈ (JSP000814.oddPrimesLe x).attach,
          (@classicalFirstPassage ε p.1 ⟨prime_of_mem_oddPrimesLe p.2⟩ : ℝ)
        = ∑ p ∈ (JSP000814.oddPrimesLe x).attach, (Erdos981.f' ε p.1 : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have : Fact p.1.Prime := ⟨prime_of_mem_oddPrimesLe p.2⟩
          exact_mod_cast classicalFirstPassage_eq_f' ε p.1
      _ = ∑ p ∈ JSP000814.oddPrimesLe x, (Erdos981.f' ε p : ℝ) :=
          Finset.sum_attach (JSP000814.oddPrimesLe x) (fun p => (Erdos981.f' ε p : ℝ))
  rw [hsum]

/-- **Classical Elliott Theorem (`[El69]`, `[TaZh25]` Conjecture 1.1)**:
Sum over odd primes $p \le x$ of `classicalEventual ε p` (defined using `legendreSym p n`
and `1 ≤ m`) is asymptotic to $c_\varepsilon \frac{x}{\log x}$ with $c_\varepsilon > 0$. -/
theorem elliott_classical_odd_primes_le (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ =>
      (∑ p ∈ (JSP000814.oddPrimesLe x).attach,
        (@classicalEventual ε p.1 ⟨prime_of_mem_oddPrimesLe p.2⟩ : ℝ)) *
        Real.log x / x) atTop (𝓝 c) := by
  obtain ⟨c, hc_pos, hlim⟩ := Erdos981.erdos_981 ε hε
  refine ⟨c, hc_pos, ?_⟩
  have hodd := tendsto_oddPrimesLe_iff_primesBelow hε (Erdos981.f ε)
    (fun _ _ => le_rfl) hlim
  refine hodd.congr fun x => ?_
  have hsum : ∑ p ∈ (JSP000814.oddPrimesLe x).attach,
      (@classicalEventual ε p.1 ⟨prime_of_mem_oddPrimesLe p.2⟩ : ℝ) =
      ∑ p ∈ JSP000814.oddPrimesLe x, (Erdos981.f ε p : ℝ) := by
    calc
      ∑ p ∈ (JSP000814.oddPrimesLe x).attach,
          (@classicalEventual ε p.1 ⟨prime_of_mem_oddPrimesLe p.2⟩ : ℝ)
        = ∑ p ∈ (JSP000814.oddPrimesLe x).attach, (Erdos981.f ε p.1 : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have : Fact p.1.Prime := ⟨prime_of_mem_oddPrimesLe p.2⟩
          exact_mod_cast classicalEventual_eq_f ε p.1
      _ = ∑ p ∈ JSP000814.oddPrimesLe x, (Erdos981.f ε p : ℝ) :=
          Finset.sum_attach (JSP000814.oddPrimesLe x) (fun p => (Erdos981.f ε p : ℝ))
  rw [hsum]

/-- Verbatim definitional (`rfl`) check against `FormalConjectures/ErdosProblems/981.lean`
(`google-deepmind/formal-conjectures` commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`). -/
theorem fc_first_time_defeq :
    (∀ (ε : ℝ), 0 < ε →
      ∃ c > (0 : ℝ), Tendsto
        (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊,
          sInf { m : ℕ | (∑ n ≤ m, jacobiSym n p) < ε * m }) * log x / x)
        atTop (𝓝 c)) :=
  Erdos981.erdos_981.variants.first_time

theorem fc_eventual_defeq :
    (∀ (ε : ℝ), 0 < ε →
      ∃ c > (0 : ℝ), Tendsto
        (fun x ↦ (∑ p : Nat.primesBelow ⌈x⌉₊,
          sInf { m : ℕ | ∀ N ≥ m, (∑ n ≤ N, jacobiSym n p) < ε * N }) * log x / x)
        atTop (𝓝 c)) :=
  Erdos981.erdos_981

/-- info: 'JSP000814Audit.fc_first_time_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_first_time_defeq

/-- info: 'JSP000814Audit.fc_eventual_defeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fc_eventual_defeq

/-- info: 'JSP000814Audit.tang_zhang_classical_odd_primes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tang_zhang_classical_odd_primes_le

/-- info: 'JSP000814Audit.elliott_classical_odd_primes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elliott_classical_odd_primes_le

end JSP000814Audit
