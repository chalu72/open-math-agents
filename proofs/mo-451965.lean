import OMAStatements.S_mo_451965

import Mathlib

/-!
# mo-451965: the greedy test sequence of an order on ℕ: infinite range iff no maximum, and infinite complement

If `a n = v` and `a (n+1) = m` then `m ≥ v + 2`: an `lt`-maximal element of `{0, …, v}` needs a witness `l > v`
with `l < m`. So two consecutive numbers are never both values, and the complement is unbounded. Without a
maximum every step is defined and `a n ≥ 2n`; with a maximum `M` no step is defined after a value above `M`.
-/

namespace Mo451965Corrected
open OMA.S_mo_451965

theorem p555_pos (lt : ℕ → ℕ → Prop) (v : ℕ) (hex : ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l) :
    ∃ m : ℕ, nextVal lt v = some m ∧ ∀ k ≤ v, ∃ l < m, lt k l := by
  have e : nextVal lt v = some (@Nat.find _ (fun _ => Classical.propDecidable _) hex) := dif_pos hex
  exact ⟨_, e, @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex⟩

theorem p555_neg (lt : ℕ → ℕ → Prop) (v : ℕ) (hne : ¬ ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l) :
    nextVal lt v = none :=
  dif_neg hne

theorem p555_spec (lt : ℕ → ℕ → Prop) (v m : ℕ) (h : nextVal lt v = some m) :
    ∀ k ≤ v, ∃ l < m, lt k l := by
  by_cases hex : ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l
  · obtain ⟨m', e, hs⟩ := p555_pos lt v hex
    rw [h] at e
    rw [Option.some.inj e]
    exact hs
  · rw [p555_neg lt v hex] at h
    exact absurd h.symm (Option.some_ne_none m)

theorem p555_max (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (v : ℕ) :
    ∃ k ≤ v, ∀ j ≤ v, ¬ lt k j := by
  induction v with
  | zero =>
    refine ⟨0, Nat.le_refl 0, ?_⟩
    intro j hj
    rw [Nat.le_zero.mp hj]
    exact irrefl_of lt 0
  | succ v ih =>
    obtain ⟨k, hk, hmax⟩ := ih
    by_cases h : lt k (v + 1)
    · refine ⟨v + 1, Nat.le_refl (v + 1), ?_⟩
      intro j hj hlt
      rcases Nat.lt_or_ge j (v + 1) with h1 | h1
      · exact hmax j (Nat.lt_succ_iff.mp h1) (trans_of lt h hlt)
      · have e : j = v + 1 := Nat.le_antisymm hj h1
        rw [e] at hlt
        exact irrefl_of lt (v + 1) hlt
    · refine ⟨k, Nat.le_succ_of_le hk, ?_⟩
      intro j hj
      rcases Nat.lt_or_ge j (v + 1) with h1 | h1
      · exact hmax j (Nat.lt_succ_iff.mp h1)
      · have e : j = v + 1 := Nat.le_antisymm hj h1
        rw [e]
        exact h

theorem p555_gap (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (v m : ℕ)
    (h : nextVal lt v = some m) : v + 2 ≤ m := by
  obtain ⟨k, hk, hmax⟩ := p555_max lt v
  obtain ⟨l, hl, hkl⟩ := p555_spec lt v m h k hk
  have h1 : ¬ l ≤ v := fun hle => hmax l hle hkl
  omega

theorem p555_succ (lt : ℕ → ℕ → Prop) (n : ℕ) :
    seq lt (n + 1) = (seq lt n).bind (nextVal lt) :=
  rfl

theorem p555_step (lt : ℕ → ℕ → Prop) (n w : ℕ) (h : seq lt (n + 1) = some w) :
    ∃ v : ℕ, seq lt n = some v ∧ nextVal lt v = some w := by
  rw [p555_succ] at h
  cases hs : seq lt n with
  | none =>
    rw [hs] at h
    exact absurd (show (none : Option ℕ) = some w from h).symm (Option.some_ne_none w)
  | some v =>
    rw [hs] at h
    exact ⟨v, rfl, h⟩

theorem p555_mono (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (n v : ℕ) (hv : seq lt n = some v) :
    ∀ (j w : ℕ), seq lt (n + j) = some w → v + 2 * j ≤ w := by
  intro j
  induction j with
  | zero =>
    intro w hw
    have e2 : v = w := Option.some.inj (hv.symm.trans hw)
    omega
  | succ j ih =>
    intro w hw
    obtain ⟨u, hu, hn⟩ := p555_step lt (n + j) w hw
    have h1 := ih u hu
    have h2 := p555_gap lt u w hn
    omega

theorem p555_back (lt : ℕ → ℕ → Prop) (n : ℕ) :
    ∀ (j w : ℕ), seq lt (n + j) = some w → ∃ u : ℕ, seq lt n = some u := by
  intro j
  induction j with
  | zero =>
    intro w hw
    exact ⟨w, hw⟩
  | succ j ih =>
    intro w hw
    obtain ⟨u, hu, _⟩ := p555_step lt (n + j) w hw
    exact ih u hu

theorem p555_lt (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (a b v w : ℕ) (hab : a < b)
    (hv : seq lt a = some v) (hw : seq lt b = some w) : v + 2 ≤ w := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have h1 := p555_mono lt a v hv (j + 1) w hw
  omega

theorem p555_compl (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    {v : ℕ | ∃ n : ℕ, seq lt n = some v}ᶜ.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have h1 : ∃ n : ℕ, seq lt n = some (N + 1) := by
    by_contra hc
    have h := hN (show N + 1 ∈ {v : ℕ | ∃ n : ℕ, seq lt n = some v}ᶜ from hc)
    omega
  have h2 : ∃ n : ℕ, seq lt n = some (N + 2) := by
    by_contra hc
    have h := hN (show N + 2 ∈ {v : ℕ | ∃ n : ℕ, seq lt n = some v}ᶜ from hc)
    omega
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rcases Nat.lt_trichotomy a b with h | h | h
  · have h3 := p555_lt lt a b (N + 1) (N + 2) h ha hb
    omega
  · rw [h] at ha
    have e : N + 1 = N + 2 := Option.some.inj (ha.symm.trans hb)
    omega
  · have h3 := p555_lt lt b a (N + 2) (N + 1) h hb ha
    omega

theorem p555_ex (lt : ℕ → ℕ → Prop) (hno : ∀ x : ℕ, ∃ y : ℕ, lt x y) (v : ℕ) :
    ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l := by
  induction v with
  | zero =>
    obtain ⟨y, hy⟩ := hno 0
    refine ⟨y + 1, ?_⟩
    intro k hk
    rw [Nat.le_zero.mp hk]
    exact ⟨y, Nat.lt_succ_self y, hy⟩
  | succ v ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨y, hy⟩ := hno (v + 1)
    refine ⟨m + (y + 1), ?_⟩
    intro k hk
    rcases Nat.lt_or_ge k (v + 1) with h1 | h1
    · obtain ⟨l, hl, hkl⟩ := hm k (Nat.lt_succ_iff.mp h1)
      exact ⟨l, Nat.lt_of_lt_of_le hl (Nat.le_add_right m (y + 1)), hkl⟩
    · have e : k = v + 1 := Nat.le_antisymm hk h1
      rw [e]
      exact ⟨y, Nat.lt_of_lt_of_le (Nat.lt_succ_self y) (Nat.le_add_left (y + 1) m), hy⟩

theorem p555_total (lt : ℕ → ℕ → Prop) (hno : ∀ x : ℕ, ∃ y : ℕ, lt x y) (n : ℕ) :
    ∃ v : ℕ, seq lt n = some v := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨m, hm, _⟩ := p555_pos lt v (p555_ex lt hno v)
    refine ⟨m, ?_⟩
    rw [p555_succ, hv]
    exact hm

theorem p555_inf (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (hno : ∀ x : ℕ, ∃ y : ℕ, lt x y) :
    {v : ℕ | ∃ n : ℕ, seq lt n = some v}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨w, hw⟩ := p555_total lt hno (N + 1)
  have h1 : w ≤ N := hN (show w ∈ {v : ℕ | ∃ n : ℕ, seq lt n = some v} from ⟨N + 1, hw⟩)
  have h0 : seq lt 0 = some 0 := rfl
  have h2 := p555_mono lt 0 0 h0 (N + 1) w (by rw [Nat.zero_add]; exact hw)
  omega

theorem p555_fin (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt]
    (hinf : {v : ℕ | ∃ n : ℕ, seq lt n = some v}.Infinite) : ∀ x : ℕ, ∃ y : ℕ, lt x y := by
  by_contra hc
  have hc' : ∃ M : ℕ, ∀ y : ℕ, ¬ lt M y := by
    by_contra h2
    apply hc
    intro x
    by_contra h3
    exact h2 ⟨x, fun y hy => h3 ⟨y, hy⟩⟩
  obtain ⟨M, hM⟩ := hc'
  have hgt : ∀ B : ℕ, ∃ n v : ℕ, seq lt n = some v ∧ B < v := by
    intro B
    by_contra h4
    apply hinf
    apply Set.Finite.subset (Set.finite_le_nat B)
    intro v hv
    obtain ⟨n, hn⟩ := hv
    rcases Nat.lt_or_ge B v with h5 | h5
    · exact absurd ⟨n, v, hn, h5⟩ h4
    · exact h5
  obtain ⟨n, v, hn, hMv⟩ := hgt M
  obtain ⟨n', v', hn', hvv⟩ := hgt v
  have hnn : n < n' := by
    rcases Nat.lt_trichotomy n n' with h7 | h7 | h7
    · exact h7
    · rw [← h7] at hn'
      have e2 : v = v' := Option.some.inj (hn.symm.trans hn')
      omega
    · have h8 := p555_lt lt n' n v' v h7 hn' hn
      omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hnn
  obtain ⟨u, hu⟩ := p555_back lt (n + 1) j v' (by rw [Nat.add_right_comm]; exact hn')
  obtain ⟨v2, hv2, hnv⟩ := p555_step lt n u hu
  have e3 : v = v2 := Option.some.inj (hn.symm.trans hv2)
  rw [← e3] at hnv
  obtain ⟨l, _, hl⟩ := p555_spec lt v u hnv M (Nat.le_of_lt hMv)
  exact hM l hl

end Mo451965Corrected

open OMA.S_mo_451965 Mo451965Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_451965.main := by
  refine ⟨?_, ?_⟩
  · intro lt hlt
    exact ⟨fun h => @p555_fin lt hlt h, fun h => @p555_inf lt hlt h⟩
  · intro lt hlt
    exact @p555_compl lt hlt
