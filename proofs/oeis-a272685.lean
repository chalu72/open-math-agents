import OMAStatements.S_oeis_a272685

import Mathlib

/-!
# A272685: every term of A272684 is a value of A265432

Let k be in A272684, L = len k and s² = 10^L + k = concat(1,k).
1. For every j the index m_j = 1 + j·(2s + 10^L·j) gives concat(m_j,k) = (s + 10^L·j)².
2. A smaller k' (0 < k' < k, concat(1,k') a square, L' = len k') works for m_j if and only if
   Q(j) = 10^(L+L')·j² + 2s·10^L'·j + (10^L' + k') is a square. The discriminant of Q is
   4·10^L'·(k·10^L' − k'·10^L). It vanishes only if k = 10^d·k' and s² = 10^d·s'²; then d is even (2-adic
   valuation) and k = 100^(d/2)·k' with k' in A272671, which membership in A272684 excludes.
3. Over ZMod p, p ≥ 5 prime, a quadratic with non-zero leading coefficient and non-zero discriminant takes a
   non-square value: otherwise the leading coefficient is a square, the squares are closed under t ↦ t − D, and
   every element is a square.
4. For each k' < k choose a prime p larger than everything used so far and a residue class of j modulo p on
   which Q(j) is a non-square modulo p, hence not a square; merge the classes by the Chinese remainder theorem
   (induction over k'). The resulting j gives m = m_j with no smaller k' working.
-/

namespace OeisA272685Corrected
open OMA.S_oeis_a272685

/-- Lemma A: if `k * 10 ^ L' = k' * 10 ^ L` with `k' < k` and both `10 ^ L + k`, `10 ^ L' + k'`
squares, then `k` is `100 ^ e * k'` with `e ≥ 1`. -/
theorem p362_lemmaA (k k' L L' s s' : ℕ) (hk' : 0 < k') (hlt : k' < k)
    (hs : 10 ^ L + k = s * s) (hs' : 10 ^ L' + k' = s' * s')
    (h : k * 10 ^ L' = k' * 10 ^ L) : ∃ e : ℕ, 1 ≤ e ∧ k = 100 ^ e * k' := by
  have hLL : L' < L := by
    by_contra hcon
    have h1 : 10 ^ L ≤ 10 ^ L' := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hcon)
    have h2 : k' * 10 ^ L < k * 10 ^ L := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    have h3 : k * 10 ^ L ≤ k * 10 ^ L' := Nat.mul_le_mul_left k h1
    linarith
  obtain ⟨d, rfl⟩ : ∃ d, L = L' + d := ⟨L - L', by omega⟩
  have hd : 1 ≤ d := by omega
  have hY : 0 < 10 ^ L' := by positivity
  have hk : k = k' * 10 ^ d := by
    have h4 : 10 ^ L' * k = 10 ^ L' * (k' * 10 ^ d) := by
      rw [pow_add] at h
      calc 10 ^ L' * k = k * 10 ^ L' := mul_comm _ _
        _ = k' * (10 ^ L' * 10 ^ d) := h
        _ = 10 ^ L' * (k' * 10 ^ d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hY h4
  have hsq : s * s = 10 ^ d * (s' * s') := by
    rw [← hs, ← hs', hk, pow_add]
    ring
  have hspos : 0 < s * s := by
    rw [← hs]
    positivity
  have hs'pos : 0 < s' * s' := by
    rw [← hs']
    positivity
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hspos
    exact absurd hspos (by norm_num)
  have hs'0 : s' ≠ 0 := by
    intro h0
    rw [h0] at hs'pos
    exact absurd hs'pos (by norm_num)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h10 : padicValNat 2 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have hv := congrArg (padicValNat 2) hsq
  rw [padicValNat.mul hs0 hs0, padicValNat.mul (pow_ne_zero d (by norm_num))
    (mul_ne_zero hs'0 hs'0), padicValNat.mul hs'0 hs'0, padicValNat.pow, h10] at hv
  obtain ⟨e, he⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
  refine ⟨e, by omega, ?_⟩
  rw [hk, he, pow_mul, mul_comm]
  norm_num

/-- `2 ≠ 0` in `ZMod p` for `p ≥ 5`. -/
theorem p362_two_ne (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- `3 ≠ 0` in `ZMod p` for `p ≥ 5`. -/
theorem p362_three_ne (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Completing the square: the value of the quadratic at `(X - b) / (2 a)`. -/
theorem p362_shift (p : ℕ) [Fact p.Prime] (a b c X : ZMod p) (ha : a ≠ 0)
    (h2 : (2 : ZMod p) ≠ 0) :
    a * ((X - b) / (2 * a)) ^ 2 + b * ((X - b) / (2 * a)) + c =
      (X ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    have e : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  field_simp
  ring

/-- If every value `(X ^ 2 - D) / (4 a)` is a square (`p ≥ 5`), then `a` is a square. -/
theorem p362_a_sq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a D : ZMod p) (ha : a ≠ 0)
    (hall : ∀ X : ZMod p, IsSquare ((X ^ 2 - D) / (4 * a))) : IsSquare a := by
  have h2 := p362_two_ne p hp
  have h3 := p362_three_ne p hp
  have h4 : (4 : ZMod p) ≠ 0 := by
    have e : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  obtain ⟨u, hu0, huD⟩ : ∃ u : ZMod p, u ≠ 0 ∧ u ^ 2 ≠ D := by
    by_cases h1 : (1 : ZMod p) ^ 2 = D
    · refine ⟨2, h2, ?_⟩
      intro h22
      apply h3
      have e : (2 : ZMod p) ^ 2 = 1 ^ 2 := h22.trans h1.symm
      linear_combination e
    · exact ⟨1, one_ne_zero, h1⟩
  obtain ⟨w, hw⟩ := hall ((u + D / u) / 2)
  have hY : (D / u - u) / 2 ≠ 0 := by
    intro h
    apply huD
    have h5 : D / u - u = 0 := by
      rcases div_eq_zero_iff.mp h with h' | h'
      · exact h'
      · exact absurd h' h2
    have h6 : D = u * u := (div_eq_iff hu0).mp (sub_eq_zero.mp h5)
    rw [h6, sq]
  have e1 : ((u + D / u) / 2) ^ 2 - D = ((D / u - u) / 2) ^ 2 := by
    field_simp
    ring
  have key : ((D / u - u) / 2) ^ 2 = 4 * a * (w * w) := by
    rw [← hw, ← e1]
    field_simp
  have hw0 : w ≠ 0 := by
    intro h0
    apply hY
    have h7 : ((D / u - u) / 2) ^ 2 = 0 := by
      rw [key, h0]
      ring
    exact (pow_eq_zero_iff (by norm_num)).mp h7
  refine ⟨(D / u - u) / 2 / (2 * w), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero h2 hw0) (mul_ne_zero h2 hw0))]
  linear_combination (-1 : ZMod p) * key

/-- If every `(X ^ 2 - D) / (4 a)` is a square and `a` is a square, then every `-n D` is a square. -/
theorem p362_closure (p : ℕ) [Fact p.Prime] (a D : ZMod p) (ha : a ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (hall : ∀ X : ZMod p, IsSquare ((X ^ 2 - D) / (4 * a))) (hsq : IsSquare a) (n : ℕ) :
    IsSquare (-(n : ZMod p) * D) := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    have e : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  obtain ⟨e, he⟩ := hsq
  induction n with
  | zero => exact ⟨0, by rw [Nat.cast_zero, neg_zero, zero_mul, zero_mul]⟩
  | succ n ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨w, hw⟩ := hall X
    refine ⟨2 * e * w, ?_⟩
    have h5 : X ^ 2 - D = 4 * a * (w * w) := by
      rw [← hw]
      field_simp
    push_cast
    linear_combination hX + h5 + 4 * w * w * he

/-- Lemma B: over `ZMod p`, `p ≥ 5`, a quadratic with non-zero leading coefficient and non-zero
discriminant takes a non-square value. -/
theorem p362_lemmaB (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a b c : ZMod p) (ha : a ≠ 0)
    (hD : b ^ 2 ≠ 4 * a * c) : ∃ x : ZMod p, ¬ IsSquare (a * x ^ 2 + b * x + c) := by
  by_contra hcon0
  have hcon : ∀ x : ZMod p, IsSquare (a * x ^ 2 + b * x + c) := not_exists_not.mp hcon0
  have h2 := p362_two_ne p hp
  have hD0 : b ^ 2 - 4 * a * c ≠ 0 := sub_ne_zero.mpr hD
  have hall : ∀ X : ZMod p, IsSquare ((X ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a)) := by
    intro X
    rw [← p362_shift p a b c X ha h2]
    exact hcon _
  have hsq := p362_a_sq p hp a _ ha hall
  obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  apply hz
  have h5 := p362_closure p a _ ha h2 hall hsq ((-z / (b ^ 2 - 4 * a * c)).val)
  rw [ZMod.natCast_zmod_val] at h5
  have e : -(-z / (b ^ 2 - 4 * a * c)) * (b ^ 2 - 4 * a * c) = z := by
    field_simp
  rw [e] at h5
  exact h5

/-- Lemma D1: for one quadratic with natural coefficients and a modulus `M` there is a coprime
modulus `p` and a residue class mod `p` on which the quadratic is never a square. -/
theorem p362_one (A B C M : ℕ) (hA : A ≠ 0) (hD : B ^ 2 ≠ 4 * A * C) (hM : 0 < M) :
    ∃ p x : ℕ, 0 < p ∧ Nat.Coprime M p ∧
      ∀ j : ℕ, Nat.ModEq p j x → ¬ IsSquare (A * j ^ 2 + B * j + C) := by
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (M + B ^ 2 + 4 * A * C + A + 5)
  have hfact : Fact p.Prime := ⟨hpp⟩
  have hco : Nat.Coprime M p := by
    rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
    intro hdvd
    have h1 := Nat.le_of_dvd hM hdvd
    omega
  have ha : (A : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) h
    omega
  have hd : (B : ZMod p) ^ 2 ≠ 4 * (A : ZMod p) * (C : ZMod p) := by
    intro h
    have h' : ((B ^ 2 : ℕ) : ZMod p) = ((4 * A * C : ℕ) : ZMod p) := by
      push_cast
      exact h
    rw [ZMod.natCast_eq_natCast_iff] at h'
    exact hD (h'.eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨x, hx⟩ := p362_lemmaB p (by omega) (A : ZMod p) (B : ZMod p) (C : ZMod p) ha hd
  refine ⟨p, x.val, hpp.pos, hco, ?_⟩
  intro j hj hsq
  apply hx
  have hjx : (j : ZMod p) = x := by
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hj
  obtain ⟨t, ht⟩ := hsq
  refine ⟨(t : ZMod p), ?_⟩
  have hc : ((A * j ^ 2 + B * j + C : ℕ) : ZMod p) = (t : ZMod p) * (t : ZMod p) := by
    rw [ht, Nat.cast_mul]
  rw [← hjx, ← hc]
  push_cast
  ring

/-- Lemma D: finitely many quadratics (those with index `i < N` satisfying `P i`) are
simultaneously non-squares on a suitable residue class. -/
theorem p362_avoid (A B C : ℕ → ℕ) (P : ℕ → Prop) (hA : ∀ i, P i → A i ≠ 0)
    (hD : ∀ i, P i → B i ^ 2 ≠ 4 * A i * C i) (N : ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ j : ℕ, Nat.ModEq M j r → ∀ i : ℕ, i < N → P i →
      ¬ IsSquare (A i * j ^ 2 + B i * j + C i) := by
  induction N with
  | zero => exact ⟨1, 0, Nat.one_pos, fun j _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨M, r, hM, h⟩ := ih
    by_cases hP : P N
    · obtain ⟨p, x, hp, hco, hx⟩ := p362_one (A N) (B N) (C N) M (hA N hP) (hD N hP) hM
      obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder hco r x
      refine ⟨M * p, z, Nat.mul_pos hM hp, ?_⟩
      intro j hj i hi hPi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h j ((Nat.ModEq.of_mul_right p hj).trans hz1) i hlt hPi
      · exact hx j ((Nat.ModEq.of_mul_left M hj).trans hz2)
    · refine ⟨M, r, hM, ?_⟩
      intro j hj i hi hPi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h j hj i hlt hPi
      · exact absurd hPi hP

/-- The discriminant of the quadratic belonging to a competitor `i` is non-zero. -/
theorem p362_disc (k i L Li s s' : ℕ) (hi : 0 < i) (hlt : i < k) (hs : 10 ^ L + k = s * s)
    (hs' : 10 ^ Li + i = s' * s') (hno : ¬ ∃ e : ℕ, 1 ≤ e ∧ k = 100 ^ e * i) :
    (2 * s * 10 ^ Li) ^ 2 ≠ 4 * 10 ^ (L + Li) * (10 ^ Li + i) := by
  intro h
  apply hno
  apply p362_lemmaA k i L Li s s' hi hlt hs hs'
  have hY : 0 < 4 * 10 ^ Li := by positivity
  apply Nat.eq_of_mul_eq_mul_left hY
  rw [pow_add] at h
  have e : (2 * s * 10 ^ Li) ^ 2 = 4 * 10 ^ Li * 10 ^ Li * (s * s) := by ring
  rw [e, ← hs] at h
  linarith

end OeisA272685Corrected

open OMA.S_oeis_a272685 OeisA272685Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a272685.main := by
  intro k hk
  obtain ⟨⟨hkpos, s, hs⟩, hno⟩ := hk
  have hs1 : 10 ^ OMA.S_oeis_a272685.len k + k = s * s := by
    rw [← hs]
    unfold OMA.S_oeis_a272685.cat
    rw [one_mul]
  obtain ⟨M, r, hM, h⟩ := p362_avoid
    (fun i => 10 ^ (OMA.S_oeis_a272685.len k + OMA.S_oeis_a272685.len i))
    (fun i => 2 * s * 10 ^ OMA.S_oeis_a272685.len i)
    (fun i => 10 ^ OMA.S_oeis_a272685.len i + i)
    (fun i => 0 < i ∧ i < k ∧ IsSquare (OMA.S_oeis_a272685.cat 1 i))
    (fun i _ => pow_ne_zero _ (by norm_num))
    (fun i hi => by
      obtain ⟨hipos, hilt, s', hs'⟩ := hi
      have hs1' : 10 ^ OMA.S_oeis_a272685.len i + i = s' * s' := by
        rw [← hs']
        unfold OMA.S_oeis_a272685.cat
        rw [one_mul]
      exact p362_disc k i _ _ s s' hipos hilt hs1 hs1'
        (fun ⟨e, he, hke⟩ => hno ⟨e, i, he, ⟨hipos, s', hs'⟩, hke⟩))
    k
  refine ⟨1 + r * (2 * s + 10 ^ OMA.S_oeis_a272685.len k * r), ⟨s, hs⟩,
    ⟨s + 10 ^ OMA.S_oeis_a272685.len k * r, ?_⟩, ?_⟩
  · unfold OMA.S_oeis_a272685.cat
    have e : (1 + r * (2 * s + 10 ^ OMA.S_oeis_a272685.len k * r)) *
        10 ^ OMA.S_oeis_a272685.len k + k =
        (10 ^ OMA.S_oeis_a272685.len k + k) + (2 * s * (10 ^ OMA.S_oeis_a272685.len k * r) +
          10 ^ OMA.S_oeis_a272685.len k * r * (10 ^ OMA.S_oeis_a272685.len k * r)) := by
      ring
    rw [e, hs1]
    ring
  · intro k' hk'pos hk'lt hboth
    have e : 10 ^ (OMA.S_oeis_a272685.len k + OMA.S_oeis_a272685.len k') * r ^ 2 +
        2 * s * 10 ^ OMA.S_oeis_a272685.len k' * r + (10 ^ OMA.S_oeis_a272685.len k' + k') =
        OMA.S_oeis_a272685.cat (1 + r * (2 * s + 10 ^ OMA.S_oeis_a272685.len k * r)) k' := by
      unfold OMA.S_oeis_a272685.cat
      rw [pow_add]
      ring
    have h8 := h r (Nat.ModEq.refl r) k' hk'lt ⟨hk'pos, hk'lt, hboth.1⟩
    apply h8
    show IsSquare (10 ^ (OMA.S_oeis_a272685.len k + OMA.S_oeis_a272685.len k') * r ^ 2 +
        2 * s * 10 ^ OMA.S_oeis_a272685.len k' * r + (10 ^ OMA.S_oeis_a272685.len k' + k'))
    rw [e]
    exact hboth.2
