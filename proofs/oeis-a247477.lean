import OMAStatements.S_oeis_a247477
import Mathlib

/-!
# A247477: the first sixteen terms of the sequence of the comment (with 300), proved

`b(n)` is the least `k ≥ 1` whose largest superdivisor `a(k)` is `n`, or 0 if there is none.

* Odd `m` (`odd_never`): if `m` is a superdivisor of `k = m d`, the first two divisibilities give
  `d^(d-1) ≡ 1` and `d^(m d - 1) ≡ -1` modulo `m + 1`, hence `d^(m-1) ≡ -1 (mod m + 1)`. For
  `m = 3, 5, ..., 15` no residue has this property (checked over `ZMod (m + 1)`), so these `m`
  are never superdivisors and `b(m) = 0`.
* Even `m` (`even_case`): `a(k) = m` forces `m ∣ k`, so only the multiples `k = m d` matter;
  for `d ≤ 2m` the number `m` is not a superdivisor of `m d`, and `a(m (2m + 1)) = m`, both by
  evaluation. Hence `b(m) = m (2m + 1)`: 10, 36, 78, 136, 210, 300, 406.
* `b(0) = 2` and `b(1) = 1` directly.
-/

namespace A247477Corrected

open OMA.S_oeis_a247477

/-- A positive value of `a` is a superdivisor. -/
lemma sup_attained (k m : ℕ) (hm : 0 < m) (h : a k = m) : IsSuperdivisor k m := by
  unfold a at h
  have hne : ((Finset.Icc 1 k).filter (IsSuperdivisor k)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at h
    simp at h
    omega
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hsup] at h
  simp only [id] at h
  subst h
  exact (Finset.mem_filter.mp hi).2

lemma b_eq (n k : ℕ) (hk : 1 ≤ k ∧ a k = n) (hmin : ∀ j, 1 ≤ j → a j = n → k ≤ j) : b n = k :=
  le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k, hk⟩ (fun j hj => hmin j hj.1 hj.2))

lemma b_zero_of (n : ℕ) (h : ∀ j, 1 ≤ j → a j ≠ n) : b n = 0 := by
  unfold b
  have : {k : ℕ | 1 ≤ k ∧ a k = n} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact h j
  rw [this]
  exact Nat.sInf_empty

/-- An odd `m` for which no residue `x` modulo `m + 1` has `x^(m-1) = -1` is never a superdivisor. -/
lemma odd_never (m : ℕ) (hm : 0 < m) (hx : ∀ x : ZMod (m + 1), x ^ (m - 1) ≠ -1) :
    ∀ k, ¬ IsSuperdivisor k m := by
  rintro k ⟨_, hdvd, h1, h2, _⟩
  obtain ⟨d, rfl⟩ := hdvd
  have hq : m * d / m = d := Nat.mul_div_cancel_left d hm
  rw [hq] at h1 h2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h1
  have hs : d + m * d = d * (m + 1) := by ring
  rw [hs] at h1 h2
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, m = f + 1 := ⟨m - 1, by omega⟩
  have e1 : (e + 1) ^ (e + 1) + (f + 1) * (e + 1) = (e + 1) * ((e + 1) ^ e + (f + 1)) := by
    rw [pow_succ]; ring
  have hk : (f + 1) * (e + 1) = (e * (f + 1) + f) + 1 := by ring
  have e2 : (e + 1) ^ ((f + 1) * (e + 1)) + (e + 1) =
      (e + 1) * ((e + 1) ^ (e * (f + 1) + f) + 1) := by
    rw [hk, pow_succ]; ring
  rw [e1] at h1
  rw [e2] at h2
  have g1 : (f + 1 + 1) ∣ (e + 1) ^ e + (f + 1) := (Nat.mul_dvd_mul_iff_left (by omega)).mp h1
  have g2 : (f + 1 + 1) ∣ (e + 1) ^ (e * (f + 1) + f) + 1 :=
    (Nat.mul_dvd_mul_iff_left (by omega)).mp h2
  have hm1 : ((f + 1 : ℕ) : ZMod (f + 1 + 1)) = -1 := by
    have : ((f + 1 + 1 : ℕ) : ZMod (f + 1 + 1)) = 0 := ZMod.natCast_self (f + 1 + 1)
    push_cast at this ⊢
    linear_combination this
  have z1 : ((e + 1 : ℕ) : ZMod (f + 1 + 1)) ^ e = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr g1
    rw [Nat.cast_add, hm1, Nat.cast_pow] at this
    linear_combination this
  have z2 : ((e + 1 : ℕ) : ZMod (f + 1 + 1)) ^ (e * (f + 1) + f) = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr g2
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
    linear_combination this
  rw [pow_add, pow_mul, z1, one_pow, one_mul] at z2
  exact hx _ (by simpa using z2)

/-- An even `m` whose smallest multiple with superdivisor `m` is `m (2m + 1)`. -/
lemma even_case (m : ℕ) (hm : 0 < m) (h1 : ∀ d < 2 * m + 1, ¬ IsSuperdivisor (m * d) m)
    (h2 : a (m * (2 * m + 1)) = m) : b m = m * (2 * m + 1) := by
  apply b_eq
  · exact ⟨Nat.mul_pos hm (by omega), h2⟩
  · intro j hj haj
    by_contra hlt
    have hsd := sup_attained j m hm haj
    obtain ⟨d, rfl⟩ := hsd.2.1
    have hd : d < 2 * m + 1 := by
      by_contra hge
      exact hlt (Nat.mul_le_mul_left m (by omega))
    exact h1 d hd hsd

lemma b0 : b 0 = 2 := by
  apply b_eq
  · exact ⟨by norm_num, by decide +kernel⟩
  · intro j hj haj
    by_contra hlt
    have : j = 1 := by omega
    subst this
    revert haj
    decide +kernel

lemma b1 : b 1 = 1 := b_eq 1 1 ⟨le_rfl, by decide +kernel⟩ (fun j hj _ => hj)

lemma b2 : b 2 = 10 := even_case 2 (by norm_num) (by decide +kernel) (by decide +kernel)
lemma b4 : b 4 = 36 := even_case 4 (by norm_num) (by decide +kernel) (by decide +kernel)
lemma b6 : b 6 = 78 := even_case 6 (by norm_num) (by decide +kernel) (by decide +kernel)
lemma b8 : b 8 = 136 := even_case 8 (by norm_num) (by decide +kernel) (by decide +kernel)
lemma b10 : b 10 = 210 := even_case 10 (by norm_num) (by decide +kernel) (by decide +kernel)
lemma b12 : b 12 = 300 := even_case 12 (by norm_num) (by decide +kernel) (by decide +kernel)
lemma b14 : b 14 = 406 := even_case 14 (by norm_num) (by decide +kernel) (by decide +kernel)

lemma b_odd (m : ℕ) (hm : 0 < m) (hx : ∀ x : ZMod (m + 1), x ^ (m - 1) ≠ -1) : b m = 0 :=
  b_zero_of m (fun j _ haj => odd_never m hm hx j (sup_attained j m hm haj))

lemma b3 : b 3 = 0 := b_odd 3 (by norm_num) (by decide)
lemma b5 : b 5 = 0 := b_odd 5 (by norm_num) (by decide)
lemma b7 : b 7 = 0 := b_odd 7 (by norm_num) (by decide)
lemma b9 : b 9 = 0 := b_odd 9 (by norm_num) (by decide)
lemma b11 : b 11 = 0 := b_odd 11 (by norm_num) (by decide)
lemma b13 : b 13 = 0 := b_odd 13 (by norm_num) (by decide)
lemma b15 : b 15 = 0 := b_odd 15 (by norm_num) (by decide)


end A247477Corrected

open OMA.S_oeis_a247477 A247477Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a247477.main := by
  have h : (List.range 16).map b =
      [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11, b 12, b 13, b 14, b 15] := by
    rfl
  rw [h, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
