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

public import Mathlib

@[expose] public section

/-!
# Definitions and Elementary Structural Lemmas for JSP-000814 (Erdős Problem #981)

Defines the quadratic-character partial sum balance predicate `Erdos981Property`, the
first-passage balance threshold `f'` studied by Tang and Zhang (`arXiv:2512.24631`, `[TaZh25]`),
and the eventual balance threshold `f` studied by Elliott (`Indag. Math. 31 (1969)`, `[El69]`),
matching the exact statement specifications in `FormalConjectures/ErdosProblems/981.lean`.
-/

open Finset Filter Real
open scoped Topology

namespace JSP000814

/-- Partial sum $S_N(p) = \sum_{1 \le n \le N} \left(\frac{n}{p}\right)$ of the Jacobi symbol. -/
def legendreSum (p N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, jacobiSym (n : ℤ) p

/-- Balance predicate $\sum_{n \le N} \left(\frac{n}{p}\right) < \varepsilon N$, written identically
to `Erdos981.Erdos981Property` in `FormalConjectures/ErdosProblems/981.lean`. -/
def Erdos981Property (ε : ℝ) (p : ℕ) (N : ℕ) : Prop :=
  (∑ n ≤ N, jacobiSym n p) < ε * N

/-- Eventual threshold $f_\varepsilon(p) = \inf \{ m \mid \forall N \ge m,\ S_N(p) < \varepsilon N \}$
(Elliott 1969, `[El69]`). -/
noncomputable def f (ε : ℝ) (p : ℕ) : ℕ :=
  sInf { m | ∀ N ≥ m, Erdos981Property ε p N }

/-- First-passage threshold $f'_\varepsilon(p) = \inf \{ m \mid S_m(p) < \varepsilon m \}$
(Tang and Zhang 2025, `[TaZh25]`). -/
noncomputable def f' (ε : ℝ) (p : ℕ) : ℕ :=
  sInf { m | Erdos981Property ε p m }

/-- Odd primes in `[1, ⌊x⌋₊]`. -/
noncomputable def oddPrimesLe (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ Odd p

theorem sum_Iic_jacobiSym_eq_legendreSum {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    (∑ n ≤ N, jacobiSym (n : ℤ) p) = legendreSum p N := by
  have hsplit : (Finset.Iic N : Finset ℕ) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  have hz : jacobiSym (0 : ℤ) p = 0 := jacobiSym.zero_left (by omega)
  rw [hsplit, Finset.sum_insert h0]
  simp [hz, legendreSum]

theorem erdos981Property_iff_legendreSum {ε : ℝ} {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    Erdos981Property ε p N ↔ (legendreSum p N : ℝ) < ε * (N : ℝ) := by
  unfold Erdos981Property
  rw [sum_Iic_jacobiSym_eq_legendreSum hp N]

theorem not_erdos981Property_zero {ε : ℝ} {p : ℕ} (hp : 2 ≤ p) :
    ¬ Erdos981Property ε p 0 := by
  rw [erdos981Property_iff_legendreSum hp 0]
  simp [legendreSum]

theorem abs_jacobiSym_le_one (a : ℤ) (p : ℕ) : |jacobiSym a p| ≤ 1 := by
  rcases jacobiSym.trichotomy a p with h | h | h <;> simp [h]

theorem neg_one_le_jacobiSym (a : ℤ) (p : ℕ) : (-1 : ℤ) ≤ jacobiSym a p :=
  (abs_le.mp (abs_jacobiSym_le_one a p)).1

theorem jacobiSym_le_one (a : ℤ) (p : ℕ) : jacobiSym a p ≤ 1 :=
  (abs_le.mp (abs_jacobiSym_le_one a p)).2

theorem abs_legendreSum_le (p N : ℕ) : |legendreSum p N| ≤ (N : ℤ) := by
  unfold legendreSum
  calc
    |∑ n ∈ Finset.Icc 1 N, jacobiSym (n : ℤ) p|
      ≤ ∑ n ∈ Finset.Icc 1 N, |jacobiSym (n : ℤ) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℤ) :=
        Finset.sum_le_sum fun n _ => abs_jacobiSym_le_one (n : ℤ) p
    _ = (N : ℤ) := by simp

theorem legendreSum_sub_ge {p a b : ℕ} (hab : a ≤ b) :
    legendreSum p a - ((b - a : ℕ) : ℤ) ≤ legendreSum p b := by
  have hion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
    omega
  unfold legendreSum
  rw [hion, Finset.sum_union hdisj]
  have hlow : -((b - a : ℕ) : ℤ) ≤ ∑ n ∈ Finset.Ioc a b, jacobiSym (n : ℤ) p := by
    calc
      -((b - a : ℕ) : ℤ) = ∑ _n ∈ Finset.Ioc a b, (-1 : ℤ) := by simp
      _ ≤ ∑ n ∈ Finset.Ioc a b, jacobiSym (n : ℤ) p :=
          Finset.sum_le_sum fun n _ => neg_one_le_jacobiSym (n : ℤ) p
  linarith

/-- Complete-period vanishing $\sum_{n=1}^p \left(\frac{n}{p}\right) = 0$ for an odd prime $p$. -/
theorem legendreSum_prime_eq_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    legendreSum p p = 0 := by
  have _hp : Fact p.Prime := ⟨hp⟩
  have _nz : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hodd (by decide)
  unfold legendreSum
  have hbij : (∑ n ∈ Finset.Icc 1 p, jacobiSym (n : ℤ) p) =
      ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    symm
    refine Finset.sum_bij (fun (x : ZMod p) _ => if x.val = 0 then p else x.val)
      (fun x _ => ?_) (fun x₁ _ x₂ _ heq => ?_) (fun n hn => ?_) (fun x _ => ?_)
    · simp only [Finset.mem_Icc]
      split_ifs with hx0
      · exact ⟨hp.pos, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩
    · have hlt1 := ZMod.val_lt x₁
      have hlt2 := ZMod.val_lt x₂
      split_ifs at heq with h1 h2 h2
      · exact ZMod.val_injective p (h1.trans h2.symm)
      · omega
      · omega
      · exact ZMod.val_injective p heq
    · simp only [Finset.mem_Icc] at hn
      rcases eq_or_lt_of_le hn.2 with rfl | hlt
      · exact ⟨0, Finset.mem_univ _, by simp⟩
      · refine ⟨(n : ZMod p), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt]
        have hn0 : n ≠ 0 := by omega
        simp [hn0]
    · rw [← jacobiSym.legendreSym.to_jacobiSym]
      split_ifs with hx0
      · rw [hx0]; simp [legendreSym]
      · rfl
  rw [hbij]
  have hleg : (∑ x : ZMod p, legendreSym p (x.val : ℤ)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hleg]
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  exact quadraticChar_sum_zero hchar

/-- Single-step shift $S_{N + 1}(p) + \left(\frac{N + 1}{p}\right)$ and periodicity $S_{N + p}(p) = S_N(p)$. -/
theorem legendreSum_succ (p N : ℕ) :
    legendreSum p (N + 1) = legendreSum p N + jacobiSym ((N + 1 : ℕ) : ℤ) p := by
  unfold legendreSum
  have h : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
  rw [h, Finset.sum_insert hmem]
  ring

theorem legendreSum_add_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (N : ℕ) :
    legendreSum p (N + p) = legendreSum p N := by
  induction N with
  | zero =>
    rw [zero_add, legendreSum_prime_eq_zero hp hodd]
    simp [legendreSum]
  | succ N ih =>
    rw [show N + 1 + p = N + p + 1 by omega, legendreSum_succ, ih, legendreSum_succ]
    congr 1
    have hmod : (((N + p + 1 : ℕ) : ℤ) % (p : ℤ)) = (((N + 1 : ℕ) : ℤ) % (p : ℤ)) := by
      push_cast
      rw [show (N : ℤ) + p + 1 = (N + 1) + 1 * p by ring, Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left (((N + p + 1 : ℕ) : ℤ)) p, hmod, ← jacobiSym.mod_left]

theorem legendreSum_mod_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (N : ℕ) :
    legendreSum p N = legendreSum p (N % p) := by
  conv_lhs => rw [← Nat.div_add_mod N p]
  generalize N / p = q, N % p = r
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p * (q + 1) + r = (p * q + r) + p by ring, legendreSum_add_prime hp hodd, ih]

theorem abs_legendreSum_le_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (N : ℕ) :
    |legendreSum p N| ≤ (p : ℤ) := by
  rw [legendreSum_mod_prime hp hodd N]
  exact (abs_legendreSum_le p (N % p)).trans (by exact_mod_cast (Nat.mod_lt N hp.pos).le)

theorem exists_forall_ge_erdos981Property {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) :
    ∃ m : ℕ, ∀ N ≥ m, Erdos981Property ε p N := by
  refine ⟨⌊(p : ℝ) / ε⌋₊ + 1, fun N hN => ?_⟩
  rw [erdos981Property_iff_legendreSum hp.two_le N]
  have h1 : (legendreSum p N : ℝ) ≤ (p : ℝ) := by
    have habs : |(legendreSum p N : ℝ)| ≤ (p : ℝ) := by
      exact_mod_cast abs_legendreSum_le_prime hp hodd N
    exact le_of_abs_le habs
  have h2 : (p : ℝ) / ε < (⌊(p : ℝ) / ε⌋₊ + 1 : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one ((p : ℝ) / ε)
  have h3 : (p : ℝ) < ε * (⌊(p : ℝ) / ε⌋₊ + 1 : ℝ) := by
    have := (div_lt_iff₀ hε).mp h2
    linarith
  have h4 : (⌊(p : ℝ) / ε⌋₊ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem exists_erdos981Property {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) :
    ∃ m : ℕ, Erdos981Property ε p m := by
  obtain ⟨m, hm⟩ := exists_forall_ge_erdos981Property hε hp hodd
  exact ⟨m, hm m le_rfl⟩

theorem f_spec {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∀ N ≥ f ε p, Erdos981Property ε p N :=
  Nat.sInf_mem (s := { m | ∀ N ≥ m, Erdos981Property ε p N })
    (exists_forall_ge_erdos981Property hε hp hodd)

theorem f'_spec {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Erdos981Property ε p (f' ε p) :=
  Nat.sInf_mem (s := { m | Erdos981Property ε p m })
    (exists_erdos981Property hε hp hodd)

theorem one_le_f' {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    1 ≤ f' ε p := by
  by_contra hlt
  have hz : f' ε p = 0 := by omega
  have hmem := f'_spec hε hp hodd
  rw [hz] at hmem
  exact not_erdos981Property_zero hp.two_le hmem

theorem f'_le_f {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    f' ε p ≤ f ε p :=
  Nat.sInf_le (f_spec hε hp hodd (f ε p) le_rfl)

theorem one_le_f {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    1 ≤ f ε p :=
  (one_le_f' hε hp hodd).trans (f'_le_f hε hp hodd)

theorem lt_f'_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) (m : ℕ) :
    m < f' ε p ↔ ∀ k ∈ Finset.Icc 1 m, ε * (k : ℝ) ≤ (legendreSum p k : ℝ) := by
  constructor
  · intro hlt k hk
    simp only [Finset.mem_Icc] at hk
    by_contra hnot
    push Not at hnot
    have hprop : Erdos981Property ε p k :=
      (erdos981Property_iff_legendreSum hp.two_le k).mpr hnot
    have hle : f' ε p ≤ k := Nat.sInf_le hprop
    omega
  · intro hall
    by_contra hge
    push Not at hge
    have h1 := one_le_f' hε hp hodd
    have hmem : f' ε p ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨h1, hge⟩
    have hbad := hall (f' ε p) hmem
    have hgood := (erdos981Property_iff_legendreSum hp.two_le (f' ε p)).mp (f'_spec hε hp hodd)
    linarith

theorem lt_f_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p) (m : ℕ) :
    m < f ε p ↔ ∃ N ≥ m, ε * (N : ℝ) ≤ (legendreSum p N : ℝ) := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hprop : ∀ N ≥ m, Erdos981Property ε p N := fun N hN =>
      (erdos981Property_iff_legendreSum hp.two_le N).mpr (hno N hN)
    have hle : f ε p ≤ m := Nat.sInf_le hprop
    omega
  · rintro ⟨N, hNm, hbad⟩
    by_contra hge
    push Not at hge
    have hgood := (erdos981Property_iff_legendreSum hp.two_le N).mp
      (f_spec hε hp hodd N (hge.trans hNm))
    linarith

theorem pred_f_bad {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hgt : 1 < f ε p) :
    ε * ((f ε p - 1 : ℕ) : ℝ) ≤ (legendreSum p (f ε p - 1) : ℝ) := by
  set k := f ε p - 1
  have hk_lt : k < f ε p := by omega
  by_contra hlt
  push Not at hlt
  have hall : ∀ N ≥ k, Erdos981Property ε p N := by
    intro N hN
    rcases eq_or_lt_of_le hN with rfl | hgtN
    · exact (erdos981Property_iff_legendreSum hp.two_le k).mpr hlt
    · exact f_spec hε hp hodd N (by omega)
  have hle : f ε p ≤ k := Nat.sInf_le hall
  omega

end JSP000814
