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

public import JSP000814.CharacterBounds
import all PaperLib.NumberTheory.ArithmeticFunction.DivisorAsymptotics
import all PaperLib.NumberTheory.LFunctions.BurgessPrimeBound

/-!
# Fourth-Moment Estimates and Dyadic Uniform Tail Convergence

Establishes:
1. **Diagonal square-product count** (`exists_card_quadruples_isSquare_le`):
   $\#\{(a, b, c, d) \in [1, \ell]^4 : abcd = \square\} \le C_{\mathrm{sq}} \, \ell^{23/10}$.
2. **Three-regime bad-prime density bounds** (`badOddPrimes`):
   - **Range A** ($2 \le \ell \le (\log x)^3$): Siegel–Walfisz + fourth moment over odd primes.
   - **Range B** ($(\log x)^3 < \ell < x^{26/100}$): Pólya–Vinogradov + fourth moment over odd integers.
   - **Range C** ($\ell \ge x^{26/100}$): Burgess uniform vanishing (`badOddPrimes = ∅`).
3. **Uniform dyadic tail theorem** (`exists_tail_f_small`):
   for every $\varepsilon > 0$ and $\delta > 0$, there exists $K_0$ such that for every $K \ge K_0$,
   eventually as $x \to \infty$,
   $$\frac{1}{\pi_{\mathrm{odd}}(x)} \sum_{\substack{p \in \mathrm{oddPrimesLe}(x) \\ f_\varepsilon(p) > 2^K}}
       f_\varepsilon(p) \le \delta,$$
   simultaneously controlling the uniform tail of both $f_\varepsilon(p)$ (`[El69]`) and
   $f'_\varepsilon(p) \le f_\varepsilon(p)$ (`[TaZh25]`).
-/

@[expose] public section

open Asymptotics Finset Filter Real
open scoped Topology

namespace JSP000814

/-- Odd primes $p \le x$ violating balance at scale $\ell$: $\varepsilon \ell \le S_\ell(p)$. -/
noncomputable def badOddPrimes (ε : ℝ) (ℓ : ℕ) (x : ℝ) : Finset ℕ :=
  (oddPrimesLe x).filter fun p => ε * (ℓ : ℝ) ≤ (legendreSum p ℓ : ℝ)

/-! ### 1. Diagonal square-product bound in $[1, \ell]^4$ -/

private lemma eq_sqfree_of_isSquare_mul {u v d₁ s₁ d₂ s₂ : ℕ}
    (hu : s₁ ^ 2 * d₁ = u) (hv : s₂ ^ 2 * d₂ = v)
    (hs1 : 1 ≤ s₁) (hs2 : 1 ≤ s₂)
    (hd1 : Squarefree d₁) (hd2 : Squarefree d₂)
    (hsq : IsSquare (u * v)) : d₁ = d₂ := by
  obtain ⟨r, hr⟩ := hsq
  have hd1_pos : 0 < d₁ := by
    rcases eq_or_ne d₁ 0 with rfl | h
    · exact absurd hd1 (by simp)
    · omega
  have hd2_pos : 0 < d₂ := by
    rcases eq_or_ne d₂ 0 with rfl | h
    · exact absurd hd2 (by simp)
    · omega
  have hprod : (s₁ * s₂) ^ 2 * (d₁ * d₂) = r * r := by
    calc
      (s₁ * s₂) ^ 2 * (d₁ * d₂) = (s₁ ^ 2 * d₁) * (s₂ ^ 2 * d₂) := by ring
      _ = u * v := by rw [hu, hv]
      _ = r * r := hr
  have hr_ne : r ≠ 0 := by
    intro hr0; rw [hr0, mul_zero] at hprod
    have : 0 < (s₁ * s₂) ^ 2 * (d₁ * d₂) := by positivity
    omega
  apply Nat.eq_of_factorization_eq hd1_pos.ne' hd2_pos.ne'
  intro q
  by_cases hq : q.Prime
  · have hv1 : d₁.factorization q ≤ 1 := by
      by_contra hgt
      have h2 : q ^ 2 ∣ d₁ := (hq.pow_dvd_iff_le_factorization hd1_pos.ne').mpr (by omega)
      rw [sq] at h2
      exact hq.ne_one (Nat.isUnit_iff.mp (hd1 q h2))
    have hv2 : d₂.factorization q ≤ 1 := by
      by_contra hgt
      have h2 : q ^ 2 ∣ d₂ := (hq.pow_dvd_iff_le_factorization hd2_pos.ne').mpr (by omega)
      rw [sq] at h2
      exact hq.ne_one (Nat.isUnit_iff.mp (hd2 q h2))
    have hpar := congr_arg (fun m => m.factorization q) hprod
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_mul hd1_pos.ne' hd2_pos.ne',
      Nat.factorization_mul hr_ne hr_ne] at hpar
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hpar
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Number of quadruples $(a, b, c, d) \in [1, \ell]^4$ whose product $abcd$ is a perfect square
is $O(\ell^{23/10})$. -/
theorem exists_card_quadruples_isSquare_le :
    ∃ C_sq > (0 : ℝ), ∀ ℓ : ℕ, 1 ≤ ℓ →
      ((((Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ) ×ˢ
          (Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ)).filter
          fun x => IsSquare (x.1.1 * x.1.2 * x.2.1 * x.2.2)).card : ℝ) ≤
        C_sq * (ℓ : ℝ) ^ (23 / 10 : ℝ) := by
  obtain ⟨C_div, hC_div_pos, hC_div⟩ :=
    Nat.exists_pos_pow_card_primeFactors_mul_card_divisors_pow_le_mul_rpow
      (B := 1) zero_le_one 1 (ε := 1 / 20) (by norm_num)
  refine ⟨40 * C_div ^ 2, by positivity, fun ℓ hℓ => ?_⟩
  let P2 : Finset (ℕ × ℕ) := Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ
  let Q4 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := P2 ×ˢ P2
  let c₂ : ℕ → ℕ := fun u => (P2.filter fun ab => ab.1 * ab.2 = u).card
  have hc2_div : ∀ u : ℕ, 1 ≤ u → c₂ u ≤ u.divisors.card := by
    intro u hu
    dsimp [c₂]
    have hinj : ∀ a ∈ P2.filter (fun ab => ab.1 * ab.2 = u),
        ∀ b ∈ P2.filter (fun ab => ab.1 * ab.2 = u), a.1 = b.1 → a = b := by
      intro a ha b hb h1
      rcases Finset.mem_filter.mp ha with ⟨haP, hap⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hbp⟩
      have ha1_pos : 0 < a.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp haP).1).1
      ext
      · exact h1
      · rw [← h1] at hbp
        exact Nat.eq_of_mul_eq_mul_left ha1_pos (hap.trans hbp.symm)
    have hmaps : ∀ a ∈ P2.filter (fun ab => ab.1 * ab.2 = u), a.1 ∈ u.divisors := by
      intro a ha
      have hap := (Finset.mem_filter.mp ha).2
      exact Nat.mem_divisors.mpr ⟨⟨a.2, hap.symm⟩, by omega⟩
    exact Finset.card_le_card_of_injOn Prod.fst hmaps hinj
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hc2_real : ∀ u ∈ Finset.Icc 1 (ℓ ^ 2),
      (c₂ u : ℝ) ≤ C_div * (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
    have hd1 : (c₂ u : ℝ) ≤ (u.divisors.card : ℝ) := by exact_mod_cast hc2_div u hu1
    have hd2 := hC_div u hu1
    simp only [one_pow, one_mul, pow_one] at hd2
    have hu_rpow : (u : ℝ) ^ (1 / 20 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
      have hu_le : (u : ℝ) ≤ (ℓ : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; exact_mod_cast hu2
      calc
        (u : ℝ) ^ (1 / 20 : ℝ) ≤ ((ℓ : ℝ) ^ (2 : ℝ)) ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg u) hu_le (by norm_num)
        _ = (ℓ : ℝ) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul hℓ_pos.le]; norm_num
    exact hd1.trans (hd2.trans (mul_le_mul_of_nonneg_left hu_rpow hC_div_pos.le))
  let U2 : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (ℓ ^ 2) ×ˢ Finset.Icc 1 (ℓ ^ 2)).filter fun uv => IsSquare (uv.1 * uv.2)
  have hmapsQ : ∀ x ∈ Q4.filter (fun x => IsSquare (x.1.1 * x.1.2 * x.2.1 * x.2.2)),
      (x.1.1 * x.1.2, x.2.1 * x.2.2) ∈ U2 := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxQ, hsq⟩
    rcases Finset.mem_product.mp hxQ with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hx1 with ⟨ha, hb⟩
    rcases Finset.mem_product.mp hx2 with ⟨hc, hd⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
    rcases Finset.mem_Icc.mp hc with ⟨hc1, hc2⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, by nlinarith⟩,
       Finset.mem_Icc.mpr ⟨Nat.mul_pos hc1 hd1, by nlinarith⟩⟩, ?_⟩
    simpa [mul_assoc] using hsq
  have hcard_eq : (Q4.filter fun x => IsSquare (x.1.1 * x.1.2 * x.2.1 * x.2.2)).card =
      ∑ uv ∈ U2, c₂ uv.1 * c₂ uv.2 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmapsQ]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have huv_sq : IsSquare (uv.1 * uv.2) := (Finset.mem_filter.mp huv).2
    have hprod_eq : (Q4.filter (fun x => IsSquare (x.1.1 * x.1.2 * x.2.1 * x.2.2))).filter
        (fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2) = uv) =
        (P2.filter fun ab => ab.1 * ab.2 = uv.1) ×ˢ
          (P2.filter fun cd => cd.1 * cd.2 = uv.2) := by
      ext x
      simp only [Q4, Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, _⟩, e1, e2⟩
        exact ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
      · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
        refine ⟨⟨⟨h1, h2⟩, ?_⟩, e1, e2⟩
        rw [show x.1.1 * x.1.2 * x.2.1 * x.2.2 = (x.1.1 * x.1.2) * (x.2.1 * x.2.2) by ring,
          e1, e2]
        exact huv_sq
    rw [hprod_eq, Finset.card_product]
  have hU2_card : (U2.card : ℝ) ≤ 40 * (ℓ : ℝ) ^ (21 / 10 : ℝ) := by
    let S_d : ℕ → Finset ℕ := fun d => (Finset.Icc 1 ℓ).filter fun s => s ^ 2 * d ≤ ℓ ^ 2
    let Big : Finset (ℕ × (ℕ × ℕ)) :=
      (Finset.Icc 1 (ℓ ^ 2)).biUnion fun d => (S_d d ×ˢ S_d d).image fun st => (d, st)
    have hinj_map : ∃ g : ℕ × ℕ → ℕ × (ℕ × ℕ),
        (∀ uv ∈ U2, g uv ∈ Big) ∧ Set.InjOn g U2 := by
      let sqf_s : ℕ → ℕ := fun u => (exists_sq_mul_squarefree u).choose
      let sqf_d : ℕ → ℕ := fun u => (exists_sq_mul_squarefree u).choose_spec.choose
      have hsqf_spec : ∀ u : ℕ, sqf_s u ^ 2 * sqf_d u = u ∧ Squarefree (sqf_d u) :=
        fun u => (exists_sq_mul_squarefree u).choose_spec.choose_spec
      refine ⟨fun uv => (sqf_d uv.1, (sqf_s uv.1, sqf_s uv.2)), fun uv huv => ?_,
        fun uv₁ huv₁ uv₂ huv₂ heq => ?_⟩
      · rcases Finset.mem_filter.mp huv with ⟨huvI, huv_sq⟩
        rcases Finset.mem_product.mp huvI with ⟨huI, hvI⟩
        rcases Finset.mem_Icc.mp huI with ⟨hu1, hu2⟩
        rcases Finset.mem_Icc.mp hvI with ⟨hv1, hv2⟩
        obtain ⟨hu_eq, hu_sf⟩ := hsqf_spec uv.1
        obtain ⟨hv_eq, hv_sf⟩ := hsqf_spec uv.2
        set s₁ := sqf_s uv.1
        set d₁ := sqf_d uv.1
        set s₂ := sqf_s uv.2
        set d₂ := sqf_d uv.2
        have hs1_pos : 1 ≤ s₁ := by
          rcases eq_or_ne s₁ 0 with hs0 | _
          · rw [hs0] at hu_eq; simp at hu_eq; omega
          · omega
        have hs2_pos : 1 ≤ s₂ := by
          rcases eq_or_ne s₂ 0 with hs0 | _
          · rw [hs0] at hv_eq; simp at hv_eq; omega
          · omega
        have hd_eq : d₁ = d₂ :=
          eq_sqfree_of_isSquare_mul hu_eq hv_eq hs1_pos hs2_pos hu_sf hv_sf huv_sq
        have hd1_pos : 1 ≤ d₁ := by
          rcases eq_or_ne d₁ 0 with hd0 | _
          · rw [hd0] at hu_eq; simp at hu_eq; omega
          · omega
        have hd2_pos : 1 ≤ d₂ := by omega
        have hs1_sq_pos : 1 ≤ s₁ ^ 2 := Nat.pow_pos hs1_pos
        have hs2_sq_pos : 1 ≤ s₂ ^ 2 := Nat.pow_pos hs2_pos
        have hd1_le : d₁ ≤ ℓ ^ 2 := by
          have : 1 * d₁ ≤ s₁ ^ 2 * d₁ := Nat.mul_le_mul_right d₁ hs1_sq_pos
          omega
        have hs1_le : s₁ ≤ ℓ := by
          have : s₁ ^ 2 * 1 ≤ s₁ ^ 2 * d₁ := Nat.mul_le_mul_left (s₁ ^ 2) hd1_pos
          nlinarith
        have hs2_le : s₂ ≤ ℓ := by
          have : s₂ ^ 2 * 1 ≤ s₂ ^ 2 * d₂ := Nat.mul_le_mul_left (s₂ ^ 2) hd2_pos
          nlinarith
        rw [Finset.mem_biUnion]
        refine ⟨d₁, Finset.mem_Icc.mpr ⟨hd1_pos, hd1_le⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨(s₁, s₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1_pos, hs1_le⟩, ?_⟩
          dsimp only; omega
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs2_pos, hs2_le⟩, ?_⟩
          dsimp only; rw [hd_eq]; omega
      · simp only [Prod.ext_iff] at heq
        rcases heq with ⟨hd_eq1, hs_eq1, hs_eq2⟩
        rcases Finset.mem_filter.mp huv₁ with ⟨h1I, h1_sq⟩
        rcases Finset.mem_filter.mp huv₂ with ⟨h2I, h2_sq⟩
        rcases Finset.mem_product.mp h1I with ⟨hu1I, hv1I⟩
        rcases Finset.mem_product.mp h2I with ⟨hu2I, hv2I⟩
        obtain ⟨hu1_eq, hu1_sf⟩ := hsqf_spec uv₁.1
        obtain ⟨hv1_eq, hv1_sf⟩ := hsqf_spec uv₁.2
        obtain ⟨hu2_eq, hu2_sf⟩ := hsqf_spec uv₂.1
        obtain ⟨hv2_eq, hv2_sf⟩ := hsqf_spec uv₂.2
        have hs11 : 1 ≤ sqf_s uv₁.1 := by
          rcases eq_or_ne (sqf_s uv₁.1) 0 with h0 | _
          · rw [h0] at hu1_eq; simp at hu1_eq; have := (Finset.mem_Icc.mp hu1I).1; omega
          · omega
        have hs12 : 1 ≤ sqf_s uv₁.2 := by
          rcases eq_or_ne (sqf_s uv₁.2) 0 with h0 | _
          · rw [h0] at hv1_eq; simp at hv1_eq; have := (Finset.mem_Icc.mp hv1I).1; omega
          · omega
        have hs21 : 1 ≤ sqf_s uv₂.1 := by omega
        have hs22 : 1 ≤ sqf_s uv₂.2 := by omega
        have hd1_same := eq_sqfree_of_isSquare_mul hu1_eq hv1_eq hs11 hs12 hu1_sf hv1_sf h1_sq
        have hd2_same := eq_sqfree_of_isSquare_mul hu2_eq hv2_eq hs21 hs22 hu2_sf hv2_sf h2_sq
        ext
        · rw [← hu1_eq, ← hu2_eq, hs_eq1, hd_eq1]
        · rw [← hv1_eq, ← hv2_eq, hs_eq2, ← hd1_same, ← hd2_same, hd_eq1]
    obtain ⟨g, hg_maps, hg_inj⟩ := hinj_map
    have hU2_le_Big : U2.card ≤ Big.card := Finset.card_le_card_of_injOn g hg_maps hg_inj
    have hSd_card : ∀ d ∈ Finset.Icc 1 (ℓ ^ 2),
        ((S_d d).card : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 / (d : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      rcases (S_d d).eq_empty_or_nonempty with hemp | hne
      · rw [hemp]; simp; positivity
      · let m_max : ℕ := (S_d d).max' hne
        have hm_mem : m_max ∈ S_d d := Finset.max'_mem _ hne
        have hm_sq : m_max ^ 2 * d ≤ ℓ ^ 2 := (Finset.mem_filter.mp hm_mem).2
        have hsub_m : S_d d ⊆ Finset.Icc 1 m_max := fun s hs =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1,
            Finset.le_max' _ s hs⟩
        have hcard_m : (S_d d).card ≤ m_max :=
          (Finset.card_le_card hsub_m).trans (by simp)
        have hsq_real : ((S_d d).card : ℝ) ^ 2 * (d : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
          calc
            ((S_d d).card : ℝ) ^ 2 * (d : ℝ) ≤ (m_max : ℝ) ^ 2 * (d : ℝ) := by
              have : ((S_d d).card : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hcard_m
              gcongr
            _ ≤ (ℓ : ℝ) ^ 2 := by exact_mod_cast hm_sq
        exact (le_div_iff₀ hd_pos).mpr hsq_real
    have hBig_le : (Big.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), (ℓ : ℝ) ^ 2 / (d : ℝ) := by
      have h1 : Big.card ≤ ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), ((S_d d ×ˢ S_d d).image fun st => (d, st)).card :=
        Finset.card_biUnion_le
      calc
        (Big.card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (ℓ ^ 2),
            (((S_d d ×ˢ S_d d).image fun st => (d, st)).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), ((S_d d).card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun d _ => ?_
            have himg : ((S_d d ×ˢ S_d d).image fun st => (d, st)).card ≤ (S_d d ×ˢ S_d d).card :=
              Finset.card_image_le
            rw [Finset.card_product, ← sq] at himg
            exact_mod_cast himg
        _ ≤ ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), (ℓ : ℝ) ^ 2 / (d : ℝ) := Finset.sum_le_sum hSd_card
    have hℓ2_ge1 : 1 ≤ ℓ ^ 2 := by nlinarith
    have hharm : ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), (1 / (d : ℝ)) ≤ 1 + Real.log ((ℓ ^ 2 : ℕ) : ℝ) := by
      simpa [one_div] using BurgessPrimeBound.sum_Icc_one_div_le_one_add_log (K := ℓ ^ 2) hℓ2_ge1
    have hlog_bd : 1 + Real.log ((ℓ ^ 2 : ℕ) : ℝ) ≤ 40 * (ℓ : ℝ) ^ (1 / 10 : ℝ) := by
      push_cast
      rw [Real.log_pow]
      have hexp := Real.add_one_le_exp ((1 / 10 : ℝ) * Real.log (ℓ : ℝ))
      rw [mul_comm, ← Real.rpow_def_of_pos hℓ_pos] at hexp
      have hge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hℓ1 (by norm_num)
      push_cast
      linarith
    calc
      (U2.card : ℝ) ≤ (Big.card : ℝ) := by exact_mod_cast hU2_le_Big
      _ ≤ ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), (ℓ : ℝ) ^ 2 / (d : ℝ) := hBig_le
      _ = ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), (ℓ : ℝ) ^ 2 * (1 / (d : ℝ)) :=
          Finset.sum_congr rfl fun d _ => div_eq_mul_one_div _ _
      _ = (ℓ : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 (ℓ ^ 2), (1 / (d : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (ℓ : ℝ) ^ 2 * (40 * (ℓ : ℝ) ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hharm.trans hlog_bd) (by positivity)
      _ = 40 * ((ℓ : ℝ) ^ (2 : ℝ) * (ℓ : ℝ) ^ (1 / 10 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = 40 * (ℓ : ℝ) ^ (21 / 10 : ℝ) := by rw [← Real.rpow_add hℓ_pos]; norm_num
  calc
    ((((Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ) ×ˢ
        (Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ)).filter
        fun x => IsSquare (x.1.1 * x.1.2 * x.2.1 * x.2.2)).card : ℝ)
      = ∑ uv ∈ U2, (c₂ uv.1 : ℝ) * (c₂ uv.2 : ℝ) := by exact_mod_cast hcard_eq
    _ ≤ ∑ _uv ∈ U2, (C_div * (ℓ : ℝ) ^ (1 / 10 : ℝ)) * (C_div * (ℓ : ℝ) ^ (1 / 10 : ℝ)) := by
        refine Finset.sum_le_sum fun uv huv => ?_
        rcases Finset.mem_product.mp (Finset.mem_filter.mp huv).1 with ⟨hu, hv⟩
        exact mul_le_mul (hc2_real uv.1 hu) (hc2_real uv.2 hv) (Nat.cast_nonneg _) (by positivity)
    _ = (U2.card : ℝ) * (C_div ^ 2 * ((ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (1 / 10 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (40 * (ℓ : ℝ) ^ (21 / 10 : ℝ)) *
          (C_div ^ 2 * ((ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (1 / 10 : ℝ))) :=
        mul_le_mul_of_nonneg_right hU2_card (by positivity)
    _ = 40 * C_div ^ 2 *
          ((ℓ : ℝ) ^ (21 / 10 : ℝ) * (ℓ : ℝ) ^ (1 / 10 : ℝ) * (ℓ : ℝ) ^ (1 / 10 : ℝ)) := by ring
    _ = 40 * C_div ^ 2 * (ℓ : ℝ) ^ (23 / 10 : ℝ) := by
        rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; norm_num

/-! ### 2. Fourth-moment expansion and three-regime bad-prime bounds -/

private abbrev quadBox (ℓ : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ) ×ˢ (Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ)

private abbrev prod4 (w : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  w.1.1 * w.1.2 * w.2.1 * w.2.2

private lemma legendreSum_sq_eq_sum (n ℓ : ℕ) :
    (legendreSum n ℓ : ℝ) ^ 2 =
      ∑ ab ∈ Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ,
        (jacobiSym ((ab.1 * ab.2 : ℕ) : ℤ) n : ℝ) := by
  unfold legendreSum
  rw [Int.cast_sum, sq, Finset.sum_mul_sum,
    Finset.sum_product (s := Finset.Icc 1 ℓ) (t := Finset.Icc 1 ℓ)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

private lemma legendreSum_pow_four_eq_sum (n ℓ : ℕ) :
    (legendreSum n ℓ : ℝ) ^ 4 =
      ∑ w ∈ quadBox ℓ, (jacobiSym (prod4 w : ℤ) n : ℝ) := by
  have h4 : (legendreSum n ℓ : ℝ) ^ 4 = ((legendreSum n ℓ : ℝ) ^ 2) ^ 2 := by ring
  rw [h4, legendreSum_sq_eq_sum, sq, Finset.sum_mul_sum, quadBox,
    Finset.sum_product (s := Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ)
      (t := Finset.Icc 1 ℓ ×ˢ Finset.Icc 1 ℓ)]
  refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun cd _ => ?_
  dsimp only [prod4]
  push_cast
  simp only [jacobiSym.mul_left, Int.cast_mul, mul_assoc]

private lemma prod4_bounds {ℓ : ℕ} {w : (ℕ × ℕ) × (ℕ × ℕ)} (hw : w ∈ quadBox ℓ) :
    1 ≤ prod4 w ∧ prod4 w ≤ ℓ ^ 4 := by
  rcases Finset.mem_product.mp hw with ⟨h1, h2⟩
  rcases Finset.mem_product.mp h1 with ⟨ha, hb⟩
  rcases Finset.mem_product.mp h2 with ⟨hc, hd⟩
  rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
  rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
  rcases Finset.mem_Icc.mp hc with ⟨hc1, hc2⟩
  rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
  dsimp [prod4]
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha1 hb1) hc1) hd1, ?_⟩
  have h12 : w.1.1 * w.1.2 ≤ ℓ ^ 2 := by nlinarith
  have h34 : w.2.1 * w.2.2 ≤ ℓ ^ 2 := by nlinarith
  calc
    w.1.1 * w.1.2 * w.2.1 * w.2.2 = (w.1.1 * w.1.2) * (w.2.1 * w.2.2) := by ring
    _ ≤ ℓ ^ 2 * ℓ ^ 2 := Nat.mul_le_mul h12 h34
    _ = ℓ ^ 4 := by ring

private lemma sum_legendreSum_pow_four_le (S : Finset ℕ) (ℓ : ℕ) :
    (∑ n ∈ S, (legendreSum n ℓ : ℝ) ^ 4) ≤
      (((quadBox ℓ).filter fun w => IsSquare (prod4 w)).card : ℝ) * (S.card : ℝ) +
        ∑ w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
          |∑ n ∈ S, (jacobiSym (prod4 w : ℤ) n : ℝ)| := by
  have hexp : (∑ n ∈ S, (legendreSum n ℓ : ℝ) ^ 4) =
      ∑ w ∈ quadBox ℓ, ∑ n ∈ S, (jacobiSym (prod4 w : ℤ) n : ℝ) := by
    simp_rw [legendreSum_pow_four_eq_sum]
    exact Finset.sum_comm
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not (quadBox ℓ) (fun w => IsSquare (prod4 w))]
  refine add_le_add ?_ (Finset.sum_le_sum fun w _ => le_abs_self _)
  calc
    (∑ w ∈ (quadBox ℓ).filter (fun w => IsSquare (prod4 w)),
        ∑ n ∈ S, (jacobiSym (prod4 w : ℤ) n : ℝ))
      ≤ ∑ _w ∈ (quadBox ℓ).filter (fun w => IsSquare (prod4 w)), (S.card : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          calc
            (∑ n ∈ S, (jacobiSym (prod4 w : ℤ) n : ℝ))
              ≤ ∑ _n ∈ S, (1 : ℝ) :=
                Finset.sum_le_sum fun n _ => by exact_mod_cast jacobiSym_le_one (prod4 w : ℤ) n
            _ = (S.card : ℝ) := by simp
    _ = (((quadBox ℓ).filter fun w => IsSquare (prod4 w)).card : ℝ) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma card_badOddPrimes_mul_pow_four_le {η : ℝ} (hη : 0 < η) (ℓ : ℕ) (x : ℝ) :
    ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4 ≤
      ∑ p ∈ oddPrimesLe x, (legendreSum p ℓ : ℝ) ^ 4 := by
  calc
    ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4
      = ∑ _p ∈ badOddPrimes η ℓ x, (η * (ℓ : ℝ)) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ badOddPrimes η ℓ x, (legendreSum p ℓ : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hp).2 4
    _ ≤ ∑ p ∈ oddPrimesLe x, (legendreSum p ℓ : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity

private lemma quadBox_card (ℓ : ℕ) : (quadBox ℓ).card = ℓ ^ 4 := by
  simp only [quadBox, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  ring

/-- Combined three-regime bad-prime bound: for any $\eta > 0$, there exist constants
$A_1, A_2, c_{\mathrm{sw}} > 0$ and $X_0 \ge 16$ such that for all $x \ge X_0$ and all
$\ell \ge 1$ with $2^k \le \ell$ ($k \in \mathbb{N}$):
$$2^{k+1} \frac{\#\,\mathrm{badOddPrimes}(\eta, \ell, x)}{\pi_{\mathrm{odd}}(x)}
  \le A_1 (2^{-7/10})^k
    + A_2 (\log x)^{16} e^{-c_{\mathrm{sw}} \sqrt{\log x}}
    + A_2 \frac{(\log x)^{16}}{x}
    + A_2 (\log x)^{-11/10}
    + A_2 (\log x) \, x^{-21/125}.$$ -/
private theorem exists_uniform_dyadic_cell_bound {η : ℝ} (hη : 0 < η) :
    ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ c_sw > (0 : ℝ), ∃ X₀ ≥ (16 : ℝ),
      ∀ {x : ℝ}, X₀ ≤ x → ∀ (k ℓ : ℕ), 1 ≤ ℓ → 2 ^ k ≤ ℓ →
        (2 : ℝ) ^ (k + 1) * (((badOddPrimes η ℓ x).card : ℝ) / ((oddPrimesLe x).card : ℝ)) ≤
          A₁ * ((2 : ℝ) ^ (-7 / 10 : ℝ)) ^ k +
            (A₂ * (Real.log x) ^ 16 * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
              A₂ * (Real.log x) ^ 16 / x +
              A₂ * (Real.log x) ^ (-11 / 10 : ℝ) +
              A₂ * Real.log x * x ^ (-21 / 125 : ℝ)) := by
  obtain ⟨C_sq, hC_sq_pos, hC_sq⟩ := exists_card_quadruples_isSquare_le
  obtain ⟨c_sw, hc_sw_pos, hsw_all⟩ := exists_siegelWalfisz_oddPrime_jacobiSym
  obtain ⟨C_sw, hC_sw_pos, hsw⟩ := hsw_all 13 (by norm_num)
  obtain ⟨C_pv, hC_pv_pos, hpv⟩ := exists_polyaVinogradov_odd_jacobiSym
  obtain ⟨X_B, hX_B_ge3, hburg⟩ := exists_burgess_uniform_cutoff (ε := 2 * η) (by positivity)
  obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
  let A₁ : ℝ := 2 * C_sq / η ^ 4 + 1
  let A₂ : ℝ := 16 * C_sw / η ^ 4 + 32 / η ^ 4 + 4 * C_sq / η ^ 4 + 4 * C_pv / η ^ 4 + 1
  let X₀ : ℝ := max (max X_B X_pnt) (Real.exp 4 + 16)
  refine ⟨A₁, by positivity, A₂, by positivity, c_sw, hc_sw_pos, X₀, ?_, fun {x} hx k ℓ hℓ h2k => ?_⟩
  · have : (16 : ℝ) ≤ Real.exp 4 + 16 := by linarith [Real.exp_pos 4]
    exact this.trans (le_max_right _ _)
  have hx_B : X_B ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_pnt : X_pnt ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_exp4 : Real.exp 4 + 16 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : (0 : ℝ) < x := by linarith [Real.exp_pos 4]
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith [Real.exp_pos 4]
  have hlog_ge4 : (4 : ℝ) ≤ Real.log x := by
    have : Real.exp 4 ≤ x := by linarith
    calc
      (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 4) this
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by linarith
  have hpnt : x / (2 * Real.log x) ≤ ((oddPrimesLe x).card : ℝ) := hXpnt x hx_pnt
  have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) := lt_of_lt_of_le (by positivity) hpnt
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * (ℓ : ℝ) := by
    rw [pow_succ, mul_comm]
    have : (2 : ℝ) ^ k ≤ (ℓ : ℝ) := by exact_mod_cast h2k
    linarith
  have htail_nn :
      0 ≤ A₁ * ((2 : ℝ) ^ (-7 / 10 : ℝ)) ^ k ∧
      0 ≤ A₂ * (Real.log x) ^ 16 * Real.exp (-c_sw * Real.sqrt (Real.log x)) ∧
      0 ≤ A₂ * (Real.log x) ^ 16 / x ∧
      0 ≤ A₂ * (Real.log x) ^ (-11 / 10 : ℝ) ∧
      0 ≤ A₂ * Real.log x * x ^ (-21 / 125 : ℝ) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  rcases htail_nn with ⟨hnn1, hnn2, hnn3, hnn4, hnn5⟩
  -- Split into Range C (`x^(26/100) ≤ ℓ`), Range A (`ℓ ≤ (log x)^3`), and Range B (`(log x)^3 < ℓ < x^(26/100)`):
  by_cases hC : x ^ (26 / 100 : ℝ) ≤ (ℓ : ℝ)
  · -- Range C: Burgess gives `badOddPrimes η ℓ x = ∅`
    have hemp : badOddPrimes η ℓ x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_odd, hge⟩
      have hlt := hburg hx_B p hp_odd ℓ hC
      have habs := le_abs_self (legendreSum p ℓ : ℝ)
      linarith
    rw [hemp]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
    linarith
  · push Not at hC
    by_cases hA : (ℓ : ℝ) ≤ (Real.log x) ^ (3 : ℕ)
    · -- Range A: Siegel–Walfisz + fourth moment over `oddPrimesLe x`
      have h4m := (card_badOddPrimes_mul_pow_four_le hη ℓ x).trans
        (sum_legendreSum_pow_four_le (oddPrimesLe x) ℓ)
      have hdiag : (((quadBox ℓ).filter fun w => IsSquare (prod4 w)).card : ℝ) ≤
          C_sq * (ℓ : ℝ) ^ (23 / 10 : ℝ) := hC_sq ℓ hℓ
      have hoff : (∑ w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
            |∑ p ∈ oddPrimesLe x, (jacobiSym (prod4 w : ℤ) p : ℝ)|) ≤
          (ℓ : ℝ) ^ 8 * (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) := by
        calc
          (∑ w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
              |∑ p ∈ oddPrimesLe x, (jacobiSym (prod4 w : ℤ) p : ℝ)|)
            ≤ ∑ _w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
                (4 * (ℓ : ℝ) ^ 4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
                  8 * (ℓ : ℝ) ^ 4) := by
                refine Finset.sum_le_sum fun w hw => ?_
                rcases Finset.mem_filter.mp hw with ⟨hwQ, hnsq⟩
                obtain ⟨hu1, hu_le⟩ := prod4_bounds hwQ
                have hu_real : (prod4 w : ℝ) ≤ (ℓ : ℝ) ^ 4 := by exact_mod_cast hu_le
                have h4u_log : 4 * (prod4 w : ℝ) ≤ (Real.log x) ^ (13 : ℝ) := by
                  have h12 : (ℓ : ℝ) ^ 4 ≤ (Real.log x) ^ (12 : ℕ) := by
                    calc
                      (ℓ : ℝ) ^ 4 ≤ ((Real.log x) ^ (3 : ℕ)) ^ 4 :=
                        pow_le_pow_left₀ hℓ_pos.le hA 4
                      _ = (Real.log x) ^ (12 : ℕ) := by ring
                  rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                  calc
                    4 * (prod4 w : ℝ) ≤ 4 * (ℓ : ℝ) ^ 4 := by linarith
                    _ ≤ 4 * (Real.log x) ^ (12 : ℕ) := by linarith
                    _ ≤ Real.log x * (Real.log x) ^ (12 : ℕ) :=
                        mul_le_mul_of_nonneg_right hlog_ge4 (by positivity)
                    _ = (Real.log x) ^ (13 : ℕ) := by ring
                have hsw_w := hsw x (by linarith [Real.exp_pos 4]) (prod4 w) hu1 hnsq h4u_log
                have hnonneg : 0 ≤ C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) := by positivity
                nlinarith
          _ ≤ ((quadBox ℓ).card : ℝ) *
                (4 * (ℓ : ℝ) ^ 4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
                  8 * (ℓ : ℝ) ^ 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Finset.card_filter_le _ _
          _ = (ℓ : ℝ) ^ 8 * (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) := by
                rw [quadBox_card, Nat.cast_pow]; ring
      -- Divide by `π_odd(x) * (η * ℓ)^4` and multiply by `2^(k+1) ≤ 2 * ℓ`:
      have hratio : ((badOddPrimes η ℓ x).card : ℝ) / ((oddPrimesLe x).card : ℝ) ≤
          (C_sq / η ^ 4) * (ℓ : ℝ) ^ (-17 / 10 : ℝ) +
            ((ℓ : ℝ) ^ 4 / η ^ 4) * (2 * Real.log x / x) *
              (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) := by
        have hdenom_pos : 0 < ((oddPrimesLe x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4 := by positivity
        rw [div_le_iff₀ hpi_pos]
        have hstep : ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4 ≤
            C_sq * (ℓ : ℝ) ^ (23 / 10 : ℝ) * ((oddPrimesLe x).card : ℝ) +
              (ℓ : ℝ) ^ 8 * (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) := by
          linarith [mul_le_mul_of_nonneg_right hdiag (Nat.cast_nonneg (oddPrimesLe x).card)]
        have hinv_pi : 1 ≤ (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log x)).mp hpnt
          rw [div_mul_eq_mul_div, one_le_div hx_pos]
          linarith
        have h8 : (ℓ : ℝ) ^ 8 * (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) ≤
            (ℓ : ℝ) ^ 8 * (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) *
              ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hinv_pi
        have hpow_split : (ℓ : ℝ) ^ (23 / 10 : ℝ) = (ℓ : ℝ) ^ (-17 / 10 : ℝ) * (ℓ : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast (ℓ : ℝ) 4, ← Real.rpow_add hℓ_pos]
          norm_num
        rw [hpow_split] at hstep
        have h4pos : 0 < (η * (ℓ : ℝ)) ^ 4 := by positivity
        apply le_of_mul_le_mul_right _ h4pos
        calc
          ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4
            ≤ C_sq * ((ℓ : ℝ) ^ (-17 / 10 : ℝ) * (ℓ : ℝ) ^ 4) * ((oddPrimesLe x).card : ℝ) +
                (ℓ : ℝ) ^ 8 * (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8) *
                  ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ)) := by linarith
          _ = (((C_sq / η ^ 4) * (ℓ : ℝ) ^ (-17 / 10 : ℝ) +
                ((ℓ : ℝ) ^ 4 / η ^ 4) * (2 * Real.log x / x) *
                  (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8)) *
                ((oddPrimesLe x).card : ℝ)) * (η * (ℓ : ℝ)) ^ 4 := by
              field_simp
      have hterm1 : (2 * (ℓ : ℝ)) * ((C_sq / η ^ 4) * (ℓ : ℝ) ^ (-17 / 10 : ℝ)) ≤
          A₁ * ((2 : ℝ) ^ (-7 / 10 : ℝ)) ^ k := by
        have h1 : (ℓ : ℝ) * (ℓ : ℝ) ^ (-17 / 10 : ℝ) = (ℓ : ℝ) ^ (-7 / 10 : ℝ) := by
          have h1' : (ℓ : ℝ) ^ (1 : ℝ) * (ℓ : ℝ) ^ (-17 / 10 : ℝ) = (ℓ : ℝ) ^ (-7 / 10 : ℝ) := by
            rw [← Real.rpow_add hℓ_pos]; norm_num
          simpa [Real.rpow_one] using h1'
        have h2 : (ℓ : ℝ) ^ (-7 / 10 : ℝ) ≤ ((2 : ℝ) ^ (-7 / 10 : ℝ)) ^ k := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-7 / 10 : ℝ)) k,
            ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
            Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h2k) (by norm_num)
        have hA1_ge : 2 * C_sq / η ^ 4 ≤ A₁ := by dsimp [A₁]; linarith
        calc
          (2 * (ℓ : ℝ)) * ((C_sq / η ^ 4) * (ℓ : ℝ) ^ (-17 / 10 : ℝ))
            = (2 * C_sq / η ^ 4) * ((ℓ : ℝ) * (ℓ : ℝ) ^ (-17 / 10 : ℝ)) := by ring
          _ = (2 * C_sq / η ^ 4) * (ℓ : ℝ) ^ (-7 / 10 : ℝ) := by rw [h1]
          _ ≤ A₁ * ((2 : ℝ) ^ (-7 / 10 : ℝ)) ^ k :=
              mul_le_mul hA1_ge h2 (by positivity) (by positivity)
      have hterm2 : (2 * (ℓ : ℝ)) * (((ℓ : ℝ) ^ 4 / η ^ 4) * (2 * Real.log x / x) *
            (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8)) ≤
          A₂ * (Real.log x) ^ 16 * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
            A₂ * (Real.log x) ^ 16 / x := by
        have hℓ5 : (ℓ : ℝ) ^ 5 ≤ (Real.log x) ^ 15 := by
          calc
            (ℓ : ℝ) ^ 5 ≤ ((Real.log x) ^ 3) ^ 5 := pow_le_pow_left₀ hℓ_pos.le hA 5
            _ = (Real.log x) ^ 15 := by ring
        have hA2_sw : 16 * C_sw / η ^ 4 ≤ A₂ := by
          have t2 : 0 ≤ 32 / η ^ 4 := by positivity
          have t3 : 0 ≤ 4 * C_sq / η ^ 4 := by positivity
          have t4 : 0 ≤ 4 * C_pv / η ^ 4 := by positivity
          dsimp [A₂]; linarith
        have hA2_8 : 32 / η ^ 4 ≤ A₂ := by
          have t1 : 0 ≤ 16 * C_sw / η ^ 4 := by positivity
          have t3 : 0 ≤ 4 * C_sq / η ^ 4 := by positivity
          have t4 : 0 ≤ 4 * C_pv / η ^ 4 := by positivity
          dsimp [A₂]; linarith
        have hexpand : (2 * (ℓ : ℝ)) * (((ℓ : ℝ) ^ 4 / η ^ 4) * (2 * Real.log x / x) *
              (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8)) =
            (16 * C_sw / η ^ 4) * ((ℓ : ℝ) ^ 5 * Real.log x) *
              Real.exp (-c_sw * Real.sqrt (Real.log x)) +
              (32 / η ^ 4) * ((ℓ : ℝ) ^ 5 * Real.log x) / x := by
          field_simp
          ring
        rw [hexpand]
        have h16 : (ℓ : ℝ) ^ 5 * Real.log x ≤ (Real.log x) ^ 16 := by
          calc
            (ℓ : ℝ) ^ 5 * Real.log x ≤ (Real.log x) ^ 15 * Real.log x :=
              mul_le_mul_of_nonneg_right hℓ5 hlog_pos.le
            _ = (Real.log x) ^ 16 := by ring
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul hA2_sw h16 (by positivity) (by positivity)) le_rfl
            (by positivity) (by positivity)
        · rw [div_le_div_iff_of_pos_right hx_pos]
          exact mul_le_mul hA2_8 h16 (by positivity) (by positivity)
      calc
        (2 : ℝ) ^ (k + 1) * (((badOddPrimes η ℓ x).card : ℝ) / ((oddPrimesLe x).card : ℝ))
          ≤ (2 * (ℓ : ℝ)) * (((C_sq / η ^ 4) * (ℓ : ℝ) ^ (-17 / 10 : ℝ) +
              ((ℓ : ℝ) ^ 4 / η ^ 4) * (2 * Real.log x / x) *
                (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8))) :=
            mul_le_mul h2k1_le hratio (by positivity) (by positivity)
        _ = (2 * (ℓ : ℝ)) * ((C_sq / η ^ 4) * (ℓ : ℝ) ^ (-17 / 10 : ℝ)) +
              (2 * (ℓ : ℝ)) * (((ℓ : ℝ) ^ 4 / η ^ 4) * (2 * Real.log x / x) *
                (4 * C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) + 8)) := by ring
        _ ≤ A₁ * ((2 : ℝ) ^ (-7 / 10 : ℝ)) ^ k +
              (A₂ * (Real.log x) ^ 16 * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
                A₂ * (Real.log x) ^ 16 / x) := add_le_add hterm1 hterm2
        _ ≤ _ := by linarith
    · -- Range B: `(Real.log x)^3 < ℓ < x^(26/100)` — Pólya–Vinogradov over odd integers `≤ ⌊x⌋₊`
      push Not at hA
      let S_odd : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Odd
      have hsub_odd : oddPrimesLe x ⊆ S_odd := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hIcc, _, hodd⟩
        exact Finset.mem_filter.mpr ⟨hIcc, hodd⟩
      have hS_card : (S_odd.card : ℝ) ≤ x := by
        have h1 : S_odd.card ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx_pos.le)
      have h4m : ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4 ≤
          ∑ n ∈ S_odd, (legendreSum n ℓ : ℝ) ^ 4 :=
        (card_badOddPrimes_mul_pow_four_le hη ℓ x).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_odd fun _ _ _ => by positivity)
      have h4m_bound := h4m.trans (sum_legendreSum_pow_four_le S_odd ℓ)
      have hdiag : (((quadBox ℓ).filter fun w => IsSquare (prod4 w)).card : ℝ) * (S_odd.card : ℝ) ≤
          C_sq * (ℓ : ℝ) ^ (23 / 10 : ℝ) * x :=
        mul_le_mul (hC_sq ℓ hℓ) hS_card (Nat.cast_nonneg _) (by positivity)
      have hoff : (∑ w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
            |∑ n ∈ S_odd, (jacobiSym (prod4 w : ℤ) n : ℝ)|) ≤
          C_pv * (ℓ : ℝ) ^ (31 / 5 : ℝ) := by
        calc
          (∑ w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
              |∑ n ∈ S_odd, (jacobiSym (prod4 w : ℤ) n : ℝ)|)
            ≤ ∑ _w ∈ (quadBox ℓ).filter (fun w => ¬ IsSquare (prod4 w)),
                C_pv * (ℓ : ℝ) ^ (11 / 5 : ℝ) := by
                refine Finset.sum_le_sum fun w hw => ?_
                rcases Finset.mem_filter.mp hw with ⟨hwQ, hnsq⟩
                obtain ⟨hu1, hu_le⟩ := prod4_bounds hwQ
                have h1 := hpv (prod4 w) hu1 hnsq ⌊x⌋₊
                have hu_rpow : (prod4 w : ℝ) ^ (11 / 20 : ℝ) ≤ (ℓ : ℝ) ^ (11 / 5 : ℝ) := by
                  have h4 : (prod4 w : ℝ) ≤ (ℓ : ℝ) ^ (4 : ℝ) := by
                    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                    exact_mod_cast hu_le
                  calc
                    (prod4 w : ℝ) ^ (11 / 20 : ℝ) ≤ ((ℓ : ℝ) ^ (4 : ℝ)) ^ (11 / 20 : ℝ) :=
                      Real.rpow_le_rpow (Nat.cast_nonneg _) h4 (by norm_num)
                    _ = (ℓ : ℝ) ^ (11 / 5 : ℝ) := by rw [← Real.rpow_mul hℓ_pos.le]; norm_num
                exact h1.trans (mul_le_mul_of_nonneg_left hu_rpow hC_pv_pos.le)
          _ ≤ ((quadBox ℓ).card : ℝ) * (C_pv * (ℓ : ℝ) ^ (11 / 5 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Finset.card_filter_le _ _
          _ = C_pv * (ℓ : ℝ) ^ (31 / 5 : ℝ) := by
                rw [quadBox_card, Nat.cast_pow, ← Real.rpow_natCast (ℓ : ℝ) 4]
                rw [show ((ℓ : ℝ) ^ ((4 : ℕ) : ℝ)) * (C_pv * (ℓ : ℝ) ^ (11 / 5 : ℝ)) =
                  C_pv * ((ℓ : ℝ) ^ ((4 : ℕ) : ℝ) * (ℓ : ℝ) ^ (11 / 5 : ℝ)) by ring]
                rw [← Real.rpow_add hℓ_pos]
                norm_num
      have hratioB : (2 * (ℓ : ℝ)) * (((badOddPrimes η ℓ x).card : ℝ) / ((oddPrimesLe x).card : ℝ)) ≤
          (4 * C_sq / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (-7 / 10 : ℝ) +
            (4 * C_pv / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (16 / 5 : ℝ) / x := by
        rw [mul_div_assoc', div_le_iff₀ hpi_pos]
        have hinv_pi : 1 ≤ (2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ) := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log x)).mp hpnt
          rw [div_mul_eq_mul_div, one_le_div hx_pos]
          linarith
        have hstepB : ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4 ≤
            (C_sq * (ℓ : ℝ) ^ (23 / 10 : ℝ) * x + C_pv * (ℓ : ℝ) ^ (31 / 5 : ℝ)) *
              ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ)) :=
          (h4m_bound.trans (add_le_add hdiag hoff)).trans
            (le_mul_of_one_le_right (by positivity) hinv_pi)
        have hp1 : (ℓ : ℝ) ^ (23 / 10 : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) ^ (-7 / 10 : ℝ) * (ℓ : ℝ) ^ 4 := by
          have hp1' : (ℓ : ℝ) ^ (23 / 10 : ℝ) * (ℓ : ℝ) ^ (1 : ℝ) =
              (ℓ : ℝ) ^ (-7 / 10 : ℝ) * (ℓ : ℝ) ^ ((4 : ℕ) : ℝ) := by
            rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; norm_num
          simpa [Real.rpow_one, Real.rpow_natCast] using hp1'
        have hp2 : (ℓ : ℝ) ^ (31 / 5 : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) ^ (16 / 5 : ℝ) * (ℓ : ℝ) ^ 4 := by
          have hp2' : (ℓ : ℝ) ^ (31 / 5 : ℝ) * (ℓ : ℝ) ^ (1 : ℝ) =
              (ℓ : ℝ) ^ (16 / 5 : ℝ) * (ℓ : ℝ) ^ ((4 : ℕ) : ℝ) := by
            rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]; norm_num
          simpa [Real.rpow_one, Real.rpow_natCast] using hp2'
        have h4pos : 0 < (η * (ℓ : ℝ)) ^ 4 := by positivity
        apply le_of_mul_le_mul_right _ h4pos
        have hmul := mul_le_mul_of_nonneg_left hstepB (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ))
        calc
          2 * (ℓ : ℝ) * ((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4
            = (2 * (ℓ : ℝ)) * (((badOddPrimes η ℓ x).card : ℝ) * (η * (ℓ : ℝ)) ^ 4) := by ring
          _ ≤ (2 * (ℓ : ℝ)) * ((C_sq * (ℓ : ℝ) ^ (23 / 10 : ℝ) * x + C_pv * (ℓ : ℝ) ^ (31 / 5 : ℝ)) *
                ((2 * Real.log x / x) * ((oddPrimesLe x).card : ℝ))) := hmul
          _ = (2 * C_sq * ((ℓ : ℝ) ^ (23 / 10 : ℝ) * (ℓ : ℝ)) * x * (2 * Real.log x / x) +
                2 * C_pv * ((ℓ : ℝ) ^ (31 / 5 : ℝ) * (ℓ : ℝ)) * (2 * Real.log x / x)) *
                ((oddPrimesLe x).card : ℝ) := by ring
          _ = (((4 * C_sq / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (-7 / 10 : ℝ) +
                (4 * C_pv / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (16 / 5 : ℝ) / x) *
                ((oddPrimesLe x).card : ℝ)) * (η * (ℓ : ℝ)) ^ 4 := by
              rw [hp1, hp2]
              field_simp
              ring
      have hB1 : (4 * C_sq / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (-7 / 10 : ℝ) ≤
          A₂ * (Real.log x) ^ (-11 / 10 : ℝ) := by
        have hℓ_neg : (ℓ : ℝ) ^ (-7 / 10 : ℝ) ≤ (Real.log x) ^ (-21 / 10 : ℝ) := by
          have h1 : ((Real.log x) ^ (3 : ℕ)) ^ (-7 / 10 : ℝ) = (Real.log x) ^ (-21 / 10 : ℝ) := by
            rw [← Real.rpow_natCast (Real.log x) 3, ← Real.rpow_mul hlog_pos.le]
            norm_num
          rw [← h1]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hA.le (by norm_num)
        have hlog_prod : Real.log x * (Real.log x) ^ (-21 / 10 : ℝ) =
            (Real.log x) ^ (-11 / 10 : ℝ) := by
          have h1' : (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (-21 / 10 : ℝ) =
              (Real.log x) ^ (-11 / 10 : ℝ) := by
            rw [← Real.rpow_add hlog_pos]; norm_num
          simpa [Real.rpow_one] using h1'
        have hA2_sq : 4 * C_sq / η ^ 4 ≤ A₂ := by
          have t1 : 0 ≤ 16 * C_sw / η ^ 4 := by positivity
          have t2 : 0 ≤ 32 / η ^ 4 := by positivity
          have t4 : 0 ≤ 4 * C_pv / η ^ 4 := by positivity
          dsimp [A₂]; linarith
        calc
          (4 * C_sq / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (-7 / 10 : ℝ)
            ≤ (4 * C_sq / η ^ 4) * (Real.log x * (Real.log x) ^ (-21 / 10 : ℝ)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hℓ_neg hlog_pos.le) (by positivity)
          _ = (4 * C_sq / η ^ 4) * (Real.log x) ^ (-11 / 10 : ℝ) := by rw [hlog_prod]
          _ ≤ A₂ * (Real.log x) ^ (-11 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right hA2_sq (by positivity)
      have hB2 : (4 * C_pv / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (16 / 5 : ℝ) / x ≤
          A₂ * Real.log x * x ^ (-21 / 125 : ℝ) := by
        have hℓ_pos_pow : (ℓ : ℝ) ^ (16 / 5 : ℝ) / x ≤ x ^ (-21 / 125 : ℝ) := by
          rw [div_le_iff₀ hx_pos]
          calc
            (ℓ : ℝ) ^ (16 / 5 : ℝ) ≤ (x ^ (26 / 100 : ℝ)) ^ (16 / 5 : ℝ) :=
              Real.rpow_le_rpow hℓ_pos.le hC.le (by norm_num)
            _ = x ^ (104 / 125 : ℝ) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
            _ = x ^ (-21 / 125 : ℝ) * x := by
                have hx' : x ^ (104 / 125 : ℝ) = x ^ (-21 / 125 : ℝ) * x ^ (1 : ℝ) := by
                  rw [← Real.rpow_add hx_pos]; norm_num
                simpa [Real.rpow_one] using hx'
        have hA2_pv : 4 * C_pv / η ^ 4 ≤ A₂ := by
          have t1 : 0 ≤ 16 * C_sw / η ^ 4 := by positivity
          have t2 : 0 ≤ 32 / η ^ 4 := by positivity
          have t3 : 0 ≤ 4 * C_sq / η ^ 4 := by positivity
          dsimp [A₂]; linarith
        calc
          (4 * C_pv / η ^ 4) * Real.log x * (ℓ : ℝ) ^ (16 / 5 : ℝ) / x
            = (4 * C_pv / η ^ 4) * Real.log x * ((ℓ : ℝ) ^ (16 / 5 : ℝ) / x) := by ring
          _ ≤ A₂ * Real.log x * x ^ (-21 / 125 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hA2_pv hlog_pos.le) hℓ_pos_pow
                (by positivity) (by positivity)
      calc
        (2 : ℝ) ^ (k + 1) * (((badOddPrimes η ℓ x).card : ℝ) / ((oddPrimesLe x).card : ℝ))
          ≤ (2 * (ℓ : ℝ)) * (((badOddPrimes η ℓ x).card : ℝ) / ((oddPrimesLe x).card : ℝ)) :=
            mul_le_mul_of_nonneg_right h2k1_le (by positivity)
        _ ≤ A₂ * (Real.log x) ^ (-11 / 10 : ℝ) + A₂ * Real.log x * x ^ (-21 / 125 : ℝ) :=
            hratioB.trans (add_le_add hB1 hB2)
        _ ≤ _ := by linarith

/-! ### 3. Dyadic grid reduction and uniform tail convergence -/

private lemma geom_sum_mul_one_sub (r : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

private lemma sum_Icc_pow_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K M : ℕ) :
    (∑ k ∈ Finset.Icc K M, r ^ k) ≤ r ^ K / (1 - r) := by
  rw [le_div_iff₀ (by linarith)]
  have hsub : Finset.Icc K M ⊆ (Finset.range (M - K + 1)).image (K + ·) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
    exact Finset.mem_image.mpr ⟨k - K, Finset.mem_range.mpr (by omega), by omega⟩
  calc
    (∑ k ∈ Finset.Icc K M, r ^ k) * (1 - r)
      ≤ (∑ k ∈ (Finset.range (M - K + 1)).image (K + ·), r ^ k) * (1 - r) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _) (by linarith)
    _ = r ^ K * ((∑ j ∈ Finset.range (M - K + 1), r ^ j) * (1 - r)) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        simp only [pow_add, ← Finset.mul_sum]
        ring
    _ = r ^ K * (1 - r ^ (M - K + 1)) := by rw [geom_sum_mul_one_sub]
    _ ≤ r ^ K * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hr0 (M - K + 1)]) (pow_nonneg hr0 K)
    _ = r ^ K := mul_one _

private def gridPt (Q k j : ℕ) : ℕ :=
  2 ^ k + (j + 1) * (2 ^ k / Q)

private lemma exists_gridPt_bad {ε : ℝ} (hε : 0 < ε) (Q : ℕ) (hQ : ⌈4 / ε⌉₊ + 4 ≤ Q)
    {k : ℕ} (hkQ : 4 * Q ≤ 2 ^ k) {ℓ : ℕ} (hℓ_lo : 2 ^ k ≤ ℓ) (hℓ_hi : ℓ < 2 ^ (k + 1))
    {x : ℝ} {p : ℕ} (hp_mem : p ∈ oddPrimesLe x)
    (hbad : ε * (ℓ : ℝ) ≤ (legendreSum p ℓ : ℝ)) :
    ∃ j ∈ Finset.range (2 * Q), p ∈ badOddPrimes (ε / 4) (gridPt Q k j) x := by
  have hQ_pos : 0 < Q := by omega
  set L : ℕ := 2 ^ k / Q
  set r : ℕ := 2 ^ k % Q
  have hdiv_eq : Q * L + r = 2 ^ k := Nat.div_add_mod (2 ^ k) Q
  have hr_lt : r < Q := Nat.mod_lt (2 ^ k) hQ_pos
  have hL_ge4 : 4 ≤ L := by
    have : 4 * Q < Q * (L + 1) := by rw [mul_add, mul_one]; omega
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hQ_pos).mp (by rw [mul_comm 4 Q] at this; exact this))
  have hL_pos : 0 < L := by omega
  have h2k_lt : 2 ^ k < 2 * Q * L := by
    have hQL_gt : 2 ^ k - Q < Q * L := by omega
    have : 2 * Q < 2 ^ k := by omega
    rw [mul_assoc]; omega
  set j : ℕ := (ℓ - 2 ^ k) / L
  have hj_lt : j < 2 * Q := by
    rw [Nat.div_lt_iff_lt_mul hL_pos]
    have : ℓ - 2 ^ k < 2 ^ k := by
      rw [pow_succ] at hℓ_hi; omega
    omega
  refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hp_mem, ?_⟩⟩
  set g : ℕ := gridPt Q k j
  have hdiv_ℓ : L * j + (ℓ - 2 ^ k) % L = ℓ - 2 ^ k := Nat.div_add_mod (ℓ - 2 ^ k) L
  have hmod_ℓ : (ℓ - 2 ^ k) % L < L := Nat.mod_lt _ hL_pos
  have hg_def : g = 2 ^ k + L * j + L := by
    dsimp [g, gridPt]
    ring
  have hℓ_le_g : ℓ ≤ g := by rw [hg_def]; omega
  have hg_sub_le : g - ℓ ≤ L := by rw [hg_def]; omega
  have hg_le_3ℓ : g ≤ 3 * ℓ := by
    have hL_le_2k : L ≤ 2 ^ k := Nat.div_le_self _ _
    rw [hg_def]; omega
  have hL_real : (L : ℝ) ≤ (ε / 4) * (2 ^ k : ℝ) := by
    have hQL : (Q : ℝ) * (L : ℝ) ≤ (2 ^ k : ℝ) := by
      have : Q * L ≤ 2 ^ k := by omega
      exact_mod_cast this
    have hQ_real : 4 / ε ≤ (Q : ℝ) :=
      (Nat.le_ceil (4 / ε)).trans (by exact_mod_cast (by omega : ⌈4 / ε⌉₊ ≤ Q))
    have h1 : (4 : ℝ) ≤ (Q : ℝ) * ε := (div_le_iff₀ hε).mp hQ_real
    have h4L : 4 * (L : ℝ) ≤ ((Q : ℝ) * ε) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg L)
    have hQL_ε : ((Q : ℝ) * ε) * (L : ℝ) ≤ ε * (2 ^ k : ℝ) := by
      calc
        ((Q : ℝ) * ε) * (L : ℝ) = ε * ((Q : ℝ) * (L : ℝ)) := by ring
        _ ≤ ε * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_left hQL hε.le
    linarith
  have hshift : (legendreSum p ℓ : ℝ) - (L : ℝ) ≤ (legendreSum p g : ℝ) := by
    have h1 : (legendreSum p ℓ : ℝ) - ((g - ℓ : ℕ) : ℝ) ≤ (legendreSum p g : ℝ) := by
      exact_mod_cast legendreSum_sub_ge hℓ_le_g
    have h2 : ((g - ℓ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg_sub_le
    linarith
  have h2k_le_ℓ : (2 ^ k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_lo
  have hg_le_3ℓ_r : (g : ℝ) ≤ 3 * (ℓ : ℝ) := by exact_mod_cast hg_le_3ℓ
  have hε2k : (ε / 4) * (2 ^ k : ℝ) ≤ (ε / 4) * (ℓ : ℝ) :=
    mul_le_mul_of_nonneg_left h2k_le_ℓ (by positivity)
  have hεg : (ε / 4) * (g : ℝ) ≤ (3 * ε / 4) * (ℓ : ℝ) := by
    calc
      (ε / 4) * (g : ℝ) ≤ (ε / 4) * (3 * (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_le_3ℓ_r (by positivity)
      _ = (3 * ε / 4) * (ℓ : ℝ) := by ring
  linarith

private lemma f_eq_one_of_one_lt {ε : ℝ} (hε1 : 1 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    f ε p = 1 := by
  apply le_antisymm _ (one_le_f (by linarith) hp hodd)
  refine Nat.sInf_le fun N hN => ?_
  rw [erdos981Property_iff_legendreSum hp.two_le N]
  have habs : (legendreSum p N : ℝ) ≤ (N : ℝ) :=
    (le_abs_self _).trans (by exact_mod_cast abs_legendreSum_le p N)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith

/-- **Uniform Dyadic Tail Theorem** (`[El69]`, `[TaZh25]`):
For every $\varepsilon > 0$ and $\delta > 0$, there exists $K_0 \in \mathbb{N}$ such that for all
$K \ge K_0$, eventually as $x \to \infty$,
$$\frac{1}{\pi_{\mathrm{odd}}(x)}
    \sum_{\substack{p \in \mathrm{oddPrimesLe}(x) \\ 2^K < f_\varepsilon(p)}} f_\varepsilon(p)
  \le \delta.$$ -/
theorem exists_tail_f_small {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p), (f ε p : ℝ)) /
        ((oddPrimesLe x).card : ℝ) ≤ δ := by
  by_cases hε_gt1 : 1 < ε
  · refine ⟨0, fun K _ => Filter.Eventually.of_forall fun x => ?_⟩
    have hemp : (oddPrimesLe x).filter (fun p => 2 ^ K < f ε p) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hgt⟩
      rcases Finset.mem_filter.mp hp_mem with ⟨_, hp_pr, hp_odd⟩
      rw [f_eq_one_of_one_lt hε_gt1 hp_pr hp_odd] at hgt
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      omega
    rw [hemp]
    simp [hδ.le]
  push Not at hε_gt1
  let Q : ℕ := ⌈4 / ε⌉₊ + 4
  have hQ_pos : 0 < Q := by positivity
  obtain ⟨A₁, hA₁_pos, A₂, hA₂_pos, c_sw, hc_sw_pos, X₀, hX₀_ge16, hcell⟩ :=
    exists_uniform_dyadic_cell_bound (η := ε / 4) (by positivity)
  obtain ⟨X_B, hX_B_ge3, hburg_f⟩ := exists_burgess_uniform_cutoff hε
  obtain ⟨X_pnt, hXpnt⟩ := eventually_atTop.mp eventually_oddPrimesLe_ge_half_div_log
  let r : ℝ := (2 : ℝ) ^ (-7 / 10 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  -- Choose `K₀` so `2^K₀ ≥ 4*Q`, `K₀ ≥ 1`, and `(2*Q) * A₁ * r^K₀ / (1 - r) ≤ δ / 2`:
  have hr_lim : Tendsto (fun K : ℕ => (2 * (Q : ℝ)) * A₁ * (r ^ K / (1 - r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => r ^ K) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    simpa [mul_div_assoc] using (h1.div_const (1 - r)).const_mul ((2 * (Q : ℝ)) * A₁)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp hr_lim).2 (δ / 2) (by positivity))
  let K₀ : ℕ := max (max K₁ 1) (4 * Q)
  refine ⟨K₀, fun K hK => ?_⟩
  have hK_ge1 : 1 ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_ge_K1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have h2K_ge_4Q : 4 * Q ≤ 2 ^ K := by
    have h4Q_le_K : 4 * Q ≤ K := (le_max_right _ _).trans hK
    have hK_lt_2K : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  -- Show the `x`-dependent error summed over `k ≤ ⌊log x / log 2⌋₊` tends to `0` as `x → ∞`:
  let errCell : ℝ → ℝ := fun x =>
    A₂ * (Real.log x) ^ 16 * Real.exp (-c_sw * Real.sqrt (Real.log x)) +
      A₂ * (Real.log x) ^ 16 / x +
      A₂ * (Real.log x) ^ (-11 / 10 : ℝ) +
      A₂ * Real.log x * x ^ (-21 / 125 : ℝ)
  let errTotal : ℝ → ℝ := fun x =>
    (2 * (Q : ℝ)) * (Real.log x / Real.log 2 + 2) * errCell x
  have herr_tendsto : Tendsto errTotal atTop (𝓝 0) := by
    -- Bound `(log x / log 2 + 2) ≤ C_L * log x` eventually and show each of the 4 terms `→ 0`:
    let C_L : ℝ := (2 * (Q : ℝ)) * (1 / Real.log 2 + 2) * A₂
    have h1 : Tendsto (fun x : ℝ => C_L * ((Real.log x) ^ 17 * Real.exp (-c_sw * Real.sqrt (Real.log x))))
        atTop (𝓝 0) := by
      have hu : Tendsto (fun x : ℝ => c_sw * Real.sqrt (Real.log x)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc_sw_pos
      have hexp34 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 34).comp hu
      have hmul := hexp34.const_mul (C_L / c_sw ^ 34)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hsq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hlog_nn
      dsimp [Function.comp]
      have hpow34 : (c_sw * Real.sqrt (Real.log x)) ^ 34 = c_sw ^ 34 * (Real.log x) ^ 17 := by
        rw [mul_pow, show (Real.sqrt (Real.log x)) ^ 34 = (Real.sqrt (Real.log x) ^ 2) ^ 17 by ring, hsq]
      rw [hpow34, neg_mul]
      field_simp
    have h2 : Tendsto (fun x : ℝ => C_L * ((Real.log x) ^ 17 / x)) atTop (𝓝 0) := by
      have hsub := ((isLittleO_log_rpow_atTop (r := 1 / 17) (by norm_num)).tendsto_div_nhds_zero.pow 17).const_mul C_L
      simp only [zero_pow (by norm_num : 17 ≠ 0), mul_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 17 : ℝ)) 17, ← Real.rpow_mul hx0.le]
      norm_num
    have h3 : Tendsto (fun x : ℝ => C_L * (Real.log x) ^ (-1 / 10 : ℝ)) atTop (𝓝 0) := by
      have h3' := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        Real.tendsto_log_atTop).const_mul C_L
      rw [mul_zero] at h3'
      refine h3'.congr fun x => ?_
      dsimp [Function.comp]
      rw [show (-1 / 10 : ℝ) = -(1 / 10 : ℝ) by norm_num]
    have h4 : Tendsto (fun x : ℝ => C_L * ((Real.log x) ^ 2 * x ^ (-21 / 125 : ℝ))) atTop (𝓝 0) := by
      have hsub := ((isLittleO_log_rpow_atTop (r := 21 / 250) (by norm_num)).tendsto_div_nhds_zero.pow 2).const_mul C_L
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [div_pow, ← Real.rpow_natCast (x ^ (21 / 250 : ℝ)) 2, ← Real.rpow_mul hx0.le,
        show (21 / 250 : ℝ) * ((2 : ℕ) : ℝ) = 21 / 125 by push_cast; norm_num, div_eq_mul_inv,
        ← Real.rpow_neg hx0.le, show -(21 / 125 : ℝ) = -21 / 125 by norm_num]
    have hsum := ((h1.add h2).add h3).add h4
    simp only [add_zero] at hsum
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have herr_nn : 0 ≤ errTotal x := by
      dsimp [errTotal, errCell]
      positivity
    rw [Real.norm_of_nonneg herr_nn]
    have hfactor : (2 * (Q : ℝ)) * (Real.log x / Real.log 2 + 2) ≤
        (2 * (Q : ℝ)) * (1 / Real.log 2 + 2) * Real.log x := by
      have : Real.log x / Real.log 2 + 2 ≤ (1 / Real.log 2 + 2) * Real.log x := by
        rw [div_eq_mul_inv, add_mul, one_div]
        linarith
      nlinarith
    have herr_cell_nn : 0 ≤ errCell x := by dsimp [errCell]; positivity
    have hlog_m11 : Real.log x * (Real.log x) ^ (-11 / 10 : ℝ) = (Real.log x) ^ (-1 / 10 : ℝ) := by
      have h1 : (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (-11 / 10 : ℝ) = (Real.log x) ^ (-1 / 10 : ℝ) := by
        rw [← Real.rpow_add (by linarith : 0 < Real.log x)]
        norm_num
      simpa [Real.rpow_one] using h1
    calc
      errTotal x ≤ (2 * (Q : ℝ)) * (1 / Real.log 2 + 2) * Real.log x * errCell x :=
        mul_le_mul_of_nonneg_right hfactor herr_cell_nn
      _ = C_L * ((Real.log x) ^ 17 * Real.exp (-c_sw * Real.sqrt (Real.log x))) +
            C_L * ((Real.log x) ^ 17 / x) +
            C_L * (Real.log x * (Real.log x) ^ (-11 / 10 : ℝ)) +
            C_L * ((Real.log x) ^ 2 * x ^ (-21 / 125 : ℝ)) := by
          dsimp [C_L, errCell]
          ring
      _ = _ := by rw [hlog_m11]
  filter_upwards [eventually_ge_atTop (max (max X₀ X_B) X_pnt),
    (tendsto_order.mp herr_tendsto).2 (δ / 2) (by positivity)] with x hx herr_lt
  have hx0 : X₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxB : X_B ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxpnt : X_pnt ≤ x := (le_max_right _ _).trans hx
  have hx16 : (16 : ℝ) ≤ x := hX₀_ge16.trans hx0
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi_pos : 0 < ((oddPrimesLe x).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (hXpnt x hxpnt)
  set K_max : ℕ := ⌊Real.log x / Real.log 2⌋₊
  set P_tail : Finset ℕ := (oddPrimesLe x).filter fun p => 2 ^ K < f ε p
  -- Pointwise cover of `f ε p` for `p ∈ P_tail` by `(k, j) ∈ Icc K K_max ×ˢ range (2 * Q)`:
  have hp_cover : ∀ p ∈ P_tail, (f ε p : ℝ) ≤
      ∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
        if p ∈ badOddPrimes (ε / 4) (gridPt Q k j) x then (2 : ℝ) ^ (k + 1) else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_mem, hgt⟩
    rcases Finset.mem_filter.mp hp_mem with ⟨_, hp_pr, hp_odd⟩
    have hgt1 : 1 < f ε p := lt_of_le_of_lt Nat.one_le_two_pow hgt
    set N_p : ℕ := f ε p - 1
    have hNp_ge_2K : 2 ^ K ≤ N_p := by omega
    have hNp_pos : 0 < N_p := lt_of_lt_of_le (by positivity) hNp_ge_2K
    have hNp_bad : ε * (N_p : ℝ) ≤ (legendreSum p N_p : ℝ) := pred_f_bad hε hp_pr hp_odd hgt1
    have hNp_lt_x26 : (N_p : ℝ) < x ^ (26 / 100 : ℝ) := by
      by_contra hge
      push Not at hge
      have hb := hburg_f hxB p hp_mem N_p hge
      have habs := le_abs_self (legendreSum p N_p : ℝ)
      have hNp_rpos : (0 : ℝ) < N_p := by exact_mod_cast hNp_pos
      nlinarith
    set k_p : ℕ := Nat.log 2 N_p
    have hk_ge_K : K ≤ k_p := Nat.le_log_of_pow_le one_lt_two hNp_ge_2K
    have h2k_le_Np : 2 ^ k_p ≤ N_p := Nat.pow_log_le_self 2 hNp_pos.ne'
    have hNp_lt_2k1 : N_p < 2 ^ (k_p + 1) := Nat.lt_pow_succ_log_self one_lt_two N_p
    have hf_le_2k1 : (f ε p : ℝ) ≤ (2 : ℝ) ^ (k_p + 1) := by
      have : f ε p ≤ 2 ^ (k_p + 1) := by omega
      exact_mod_cast this
    have hk_le_max : k_p ≤ K_max := by
      apply Nat.le_floor
      rw [le_div_iff₀ hlog2_pos]
      have hpow_lt : ((2 : ℝ) ^ k_p) < x := by
        calc
          ((2 : ℝ) ^ k_p) ≤ (N_p : ℝ) := by exact_mod_cast h2k_le_Np
          _ < x ^ (26 / 100 : ℝ) := hNp_lt_x26
          _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = x := Real.rpow_one x
      have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
      rw [Real.log_pow] at hlog_lt
      exact hlog_lt.le
    have h4Q_le_2kp : 4 * Q ≤ 2 ^ k_p :=
      h2K_ge_4Q.trans (Nat.pow_le_pow_right (by norm_num) hk_ge_K)
    obtain ⟨j_p, hj_mem, hp_bad⟩ :=
      exists_gridPt_bad hε Q le_rfl h4Q_le_2kp h2k_le_Np hNp_lt_2k1 hp_mem hNp_bad
    have hkp_mem : k_p ∈ Finset.Icc K K_max := Finset.mem_Icc.mpr ⟨hk_ge_K, hk_le_max⟩
    calc
      (f ε p : ℝ) ≤ (2 : ℝ) ^ (k_p + 1) := hf_le_2k1
      _ = if p ∈ badOddPrimes (ε / 4) (gridPt Q k_p j_p) x then (2 : ℝ) ^ (k_p + 1) else 0 := by
          simp [hp_bad]
      _ ≤ ∑ j ∈ Finset.range (2 * Q),
            if p ∈ badOddPrimes (ε / 4) (gridPt Q k_p j) x then (2 : ℝ) ^ (k_p + 1) else 0 :=
          Finset.single_le_sum
            (f := fun j => if p ∈ badOddPrimes (ε / 4) (gridPt Q k_p j) x then (2 : ℝ) ^ (k_p + 1) else 0)
            (fun _ _ => by split_ifs <;> positivity) hj_mem
      _ ≤ ∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
            if p ∈ badOddPrimes (ε / 4) (gridPt Q k j) x then (2 : ℝ) ^ (k + 1) else 0 :=
          Finset.single_le_sum
            (f := fun k => ∑ j ∈ Finset.range (2 * Q),
              if p ∈ badOddPrimes (ε / 4) (gridPt Q k j) x then (2 : ℝ) ^ (k + 1) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hkp_mem
  have hsum_le : (∑ p ∈ P_tail, (f ε p : ℝ)) / ((oddPrimesLe x).card : ℝ) ≤
      ∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
        (2 : ℝ) ^ (k + 1) * (((badOddPrimes (ε / 4) (gridPt Q k j) x).card : ℝ) /
          ((oddPrimesLe x).card : ℝ)) := by
    rw [div_le_iff₀ hpi_pos]
    calc
      ∑ p ∈ P_tail, (f ε p : ℝ)
        ≤ ∑ p ∈ P_tail, ∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
            if p ∈ badOddPrimes (ε / 4) (gridPt Q k j) x then (2 : ℝ) ^ (k + 1) else 0 :=
          Finset.sum_le_sum hp_cover
      _ = ∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q), ∑ p ∈ P_tail,
            if p ∈ badOddPrimes (ε / 4) (gridPt Q k j) x then (2 : ℝ) ^ (k + 1) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
            (2 : ℝ) ^ (k + 1) * ((badOddPrimes (ε / 4) (gridPt Q k j) x).card : ℝ) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_filter]
          have hsub : P_tail.filter (· ∈ badOddPrimes (ε / 4) (gridPt Q k j) x) ⊆
              badOddPrimes (ε / 4) (gridPt Q k j) x := fun p hp => (Finset.mem_filter.mp hp).2
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ = (∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
            (2 : ℝ) ^ (k + 1) * (((badOddPrimes (ε / 4) (gridPt Q k j) x).card : ℝ) /
              ((oddPrimesLe x).card : ℝ))) * ((oddPrimesLe x).card : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, div_mul_cancel₀ _ hpi_pos.ne']
  -- Apply `hcell` to every `(k, j)` in the finite grid and sum:
  have hgrid_bound : (∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
        (2 : ℝ) ^ (k + 1) * (((badOddPrimes (ε / 4) (gridPt Q k j) x).card : ℝ) /
          ((oddPrimesLe x).card : ℝ))) ≤
      (2 * (Q : ℝ)) * A₁ * (r ^ K / (1 - r)) + errTotal x := by
    calc
      (∑ k ∈ Finset.Icc K K_max, ∑ j ∈ Finset.range (2 * Q),
          (2 : ℝ) ^ (k + 1) * (((badOddPrimes (ε / 4) (gridPt Q k j) x).card : ℝ) /
            ((oddPrimesLe x).card : ℝ)))
        ≤ ∑ k ∈ Finset.Icc K K_max, ∑ _j ∈ Finset.range (2 * Q),
            (A₁ * r ^ k + errCell x) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
          have hg_ge_2k : 2 ^ k ≤ gridPt Q k j := Nat.le_add_right _ _
          have hg_ge1 : 1 ≤ gridPt Q k j := Nat.one_le_two_pow.trans hg_ge_2k
          exact hcell hx0 k (gridPt Q k j) hg_ge1 hg_ge_2k
      _ = (2 * (Q : ℝ)) * A₁ * (∑ k ∈ Finset.Icc K K_max, r ^ k) +
            (2 * (Q : ℝ)) * (((Finset.Icc K K_max).card : ℝ) * errCell x) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
            mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ (2 * (Q : ℝ)) * A₁ * (r ^ K / (1 - r)) + errTotal x := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (sum_Icc_pow_le_div hr_pos.le hr_lt1 K K_max) (by positivity)) ?_
          have hcard_r : ((Finset.Icc K K_max).card : ℝ) ≤ Real.log x / Real.log 2 + 2 := by
            have hcard : (Finset.Icc K K_max).card ≤ K_max + 1 := by
              rw [Nat.card_Icc]; omega
            have hKmax_le : (K_max : ℝ) ≤ Real.log x / Real.log 2 :=
              Nat.floor_le (by positivity)
            calc
              ((Finset.Icc K K_max).card : ℝ) ≤ ((K_max + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
              _ = (K_max : ℝ) + 1 := by push_cast; ring
              _ ≤ Real.log x / Real.log 2 + 2 := by linarith
          have herr_cell_nn : 0 ≤ errCell x := by dsimp [errCell]; positivity
          rw [show errTotal x = (2 * (Q : ℝ)) * ((Real.log x / Real.log 2 + 2) * errCell x) by
            dsimp [errTotal]; ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_r herr_cell_nn)
            (by positivity)
  have hpart1 : (2 * (Q : ℝ)) * A₁ * (r ^ K / (1 - r)) < δ / 2 := hK₁ K hK_ge_K1
  linarith

end JSP000814
