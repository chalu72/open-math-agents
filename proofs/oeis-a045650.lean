import OMAStatements.S_oeis_a045650

import Mathlib

/-!
# OEIS A045650 without the spurious term 0: a(n) = ⌈e^n⌉ + n − 1 ~ e^n

Put h(i) = ⌈e^(i+1)⌉ + i. It is strictly increasing. Each h(i) is not of the form k + ⌊log k⌋: with j = i + 1 and
c = ⌈e^j⌉, k < e^j gives k ≤ c − 1 and ⌊log k⌋ ≤ j − 1, and k ≥ e^j gives k ≥ c and ⌊log k⌋ ≥ j. Conversely every positive m
that is not of this form is some h(i): otherwise k + ⌊log k⌋ < m for all k by induction, which fails at k = m. So
`Nat.nth P n = h n`, a(n) = h(n − 1) for n ≥ 1, |a(n) − e^n| ≤ n, and n = o(e^n).
-/

namespace OeisA045650Corrected
open OMA.S_oeis_a045650 OMA.S_oeis_a045650 Filter Asymptotics Real

/-- The claimed enumeration of the missing values: `h i = ⌈e^(i+1)⌉₊ + i` (which is `⌊e^j⌋ + j`
for `j = i + 1`, written with a ceiling so that irrationality of `e^j` is not needed). -/
noncomputable def a045650_h (i : ℕ) : ℕ := ⌈Real.exp ((i : ℝ) + 1)⌉₊ + i

lemma a045650_h_strictMono : StrictMono a045650_h := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold a045650_h
  have h1 : ⌈Real.exp ((i : ℝ) + 1)⌉₊ ≤ ⌈Real.exp (((i + 1 : ℕ) : ℝ) + 1)⌉₊ := by
    apply Nat.ceil_mono
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  omega

lemma a045650_h_mem (i : ℕ) : P (a045650_h i) := by
  have hc0 : 0 < ⌈Real.exp ((i : ℝ) + 1)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  refine ⟨?_, ?_⟩
  · unfold a045650_h
    omega
  · rintro ⟨k, hk1, hk⟩
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    unfold a045650_h at hk
    push_cast at hk
    rcases lt_or_ge ((k : ℝ)) (Real.exp ((i : ℝ) + 1)) with hlt | hge
    · have h1 : Real.log (k : ℝ) < (((i + 1 : ℕ) : ℤ) : ℝ) := by
        push_cast
        exact (Real.log_lt_iff_lt_exp hkpos).mpr hlt
      have h2 : ⌊Real.log (k : ℝ)⌋ < ((i + 1 : ℕ) : ℤ) := Int.floor_lt.mpr h1
      have h3 : k < ⌈Real.exp ((i : ℝ) + 1)⌉₊ := Nat.lt_ceil.mpr hlt
      push_cast at h2
      omega
    · have h1 : (((i + 1 : ℕ) : ℤ) : ℝ) ≤ Real.log (k : ℝ) := by
        push_cast
        exact (Real.le_log_iff_exp_le hkpos).mpr hge
      have h2 : ((i + 1 : ℕ) : ℤ) ≤ ⌊Real.log (k : ℝ)⌋ := Int.le_floor.mpr h1
      have h3 : ⌈Real.exp ((i : ℝ) + 1)⌉₊ ≤ k := Nat.ceil_le.mpr hge
      push_cast at h2
      omega

lemma a045650_h_surj (m : ℕ) (hm : P m) : ∃ i, a045650_h i = m := by
  obtain ⟨hm1, hne⟩ := hm
  by_contra hcon
  have key : ∀ k : ℕ, 1 ≤ k → (k : ℤ) + ⌊Real.log (k : ℝ)⌋ < (m : ℤ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h0 : ⌊Real.log ((1 : ℕ) : ℝ)⌋ = 0 := by
        rw [Nat.cast_one, Real.log_one, Int.floor_zero]
      have h1 : (m : ℤ) ≠ ((1 : ℕ) : ℤ) + ⌊Real.log ((1 : ℕ) : ℝ)⌋ := fun h => hne ⟨1, le_refl 1, h⟩
      rw [h0] at h1 ⊢
      push_cast at h1 ⊢
      omega
    | succ k hk ih =>
      have h1 : (m : ℤ) ≠ ((k + 1 : ℕ) : ℤ) + ⌊Real.log ((k + 1 : ℕ) : ℝ)⌋ :=
        fun h => hne ⟨k + 1, Nat.le_add_left 1 k, h⟩
      by_contra hnot
      have hgt : (m : ℤ) < ((k + 1 : ℕ) : ℤ) + ⌊Real.log ((k + 1 : ℕ) : ℝ)⌋ := by omega
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hfl0 : 0 ≤ ⌊Real.log (k : ℝ)⌋ :=
        Int.floor_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hk))
      have hkm : k < m := by omega
      obtain ⟨i, hi⟩ : ∃ i, m = k + i + 1 := ⟨m - k - 1, by omega⟩
      apply hcon
      refine ⟨i, ?_⟩
      have h2 : ⌊Real.log (k : ℝ)⌋ < ((i + 1 : ℕ) : ℤ) := by
        push_cast
        rw [hi] at ih
        push_cast at ih
        omega
      have h3 : ((i + 1 : ℕ) : ℤ) ≤ ⌊Real.log ((k + 1 : ℕ) : ℝ)⌋ := by
        push_cast
        rw [hi] at hgt
        push_cast at hgt
        omega
      have h4 : Real.log (k : ℝ) < (((i + 1 : ℕ) : ℤ) : ℝ) := Int.floor_lt.mp h2
      have h5 : (((i + 1 : ℕ) : ℤ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Int.le_floor.mp h3
      push_cast at h4 h5
      have h6 : (k : ℝ) < Real.exp ((i : ℝ) + 1) := (Real.log_lt_iff_lt_exp hkpos).mp h4
      have h7 : Real.exp ((i : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Real.le_log_iff_exp_le (by positivity)).mp h5
      have h8 : k < ⌈Real.exp ((i : ℝ) + 1)⌉₊ := Nat.lt_ceil.mpr h6
      have h9 : ⌈Real.exp ((i : ℝ) + 1)⌉₊ ≤ k + 1 := Nat.ceil_le.mpr h7
      unfold a045650_h
      omega
  have hmm := key m hm1
  have hfl0 : 0 ≤ ⌊Real.log (m : ℝ)⌋ :=
    Int.floor_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hm1))
  omega

lemma a045650_infinite : (Set.ofPred P).Infinite :=
  Set.infinite_of_injective_forall_mem a045650_h_strictMono.injective a045650_h_mem

lemma a045650_nth (n : ℕ) : Nat.nth P n = a045650_h n := by
  have hS : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card } :=
    fun n hf => absurd hf a045650_infinite
  have h := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := P) a045650_h
    (fun y hy => by
      obtain ⟨i, hi⟩ := a045650_h_surj y hy
      exact ⟨i, hS i, hi⟩)
    (fun i _ => a045650_h_mem i)
    (a045650_h_strictMono.strictMonoOn _)
  exact (h (hS n)).symm

lemma a045650_bound (i : ℕ) :
    ‖((a (i + 1) : ℕ) : ℝ) - Real.exp (((i + 1 : ℕ) : ℝ))‖ ≤ 1 * ‖(((i + 1 : ℕ) : ℝ))‖ := by
  have ha : a (i + 1) = a045650_h i := by
    unfold a
    rw [Nat.add_sub_cancel, a045650_nth]
  rw [ha]
  unfold a045650_h
  have h1 : Real.exp ((i : ℝ) + 1) ≤ (⌈Real.exp ((i : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈Real.exp ((i : ℝ) + 1)⌉₊ : ℝ) < Real.exp ((i : ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  push_cast
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

lemma a045650_isBigO :
    (fun n : ℕ => ((a n : ℕ) : ℝ) - Real.exp (n : ℝ)) =O[Filter.atTop] fun n : ℕ => (n : ℝ) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  exact a045650_bound i

lemma a045650_isLittleO :
    (fun n : ℕ => (n : ℝ)) =o[Filter.atTop] fun n : ℕ => Real.exp (n : ℝ) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := 1)).comp_tendsto tendsto_natCast_atTop_atTop
  refine h.congr_left ?_
  intro n
  simp only [Function.comp_apply, pow_one]

end OeisA045650Corrected

open OMA.S_oeis_a045650 OeisA045650Corrected OMA.S_oeis_a045650 Filter Asymptotics Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a045650.main := by
  exact a045650_isBigO.trans_isLittleO a045650_isLittleO
