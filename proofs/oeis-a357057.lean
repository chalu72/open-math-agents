import OMAStatements.S_oeis_a357057

import Mathlib

/-!
# OEIS A357057: the block pattern of repeated primes, starting at n = 2

Witness m = 0, p = the increasing enumeration of the odd primes. Write a for the parent sequence (`baseTerm`).
The prime search always succeeds within its fuel. An entry equal to an odd prime sits at an index 2^(i+2) − 1, an entry
equal to a product of two odd primes at an index 2^(R+3) − 2^(v+2) + 1 with v ≤ R. By induction, a(2^(i+2) − 1) = p i and
a(2^(R+3) − 2^(v+2) + 1) = p v · p (ch R v), where ch is the least partner giving an unused pair; the used pairs after
R rows are described by a state (k, t): the pairs i ≤ j with i < k, j ≤ R or i = k, j < t. Then term (R + 2) = p k, and
the state runs through the blocks.
-/

namespace OeisA357057Corrected
open OMA.S_oeis_a357057 OMA.S_oeis_a357057
open scoped BigOperators

/-! ### Layer 0: the bounded search -/

theorem a357_fp_spec (test : ℕ → Bool) : ∀ (fuel s : ℕ),
    (∃ p, s ≤ p ∧ p < s + fuel ∧ test p = true) →
    test (firstPassing test fuel s) = true ∧ s ≤ firstPassing test fuel s ∧
      ∀ x, s ≤ x → x < firstPassing test fuel s → test x = false := by
  intro fuel
  induction fuel with
  | zero =>
    rintro s ⟨p, h1, h2, -⟩
    omega
  | succ f ih =>
    rintro s ⟨p, h1, h2, h3⟩
    have e0 : firstPassing test (f + 1) s =
        if test s = true then s else firstPassing test f (s + 1) := rfl
    by_cases hs : test s = true
    · rw [e0, if_pos hs]
      exact ⟨hs, le_refl s, fun x hx1 hx2 => by omega⟩
    · rw [e0, if_neg hs]
      have hp : s ≠ p := by
        rintro rfl
        exact hs h3
      obtain ⟨g1, g2, g3⟩ := ih (s + 1) ⟨p, by omega, by omega, h3⟩
      refine ⟨g1, by omega, fun x hx1 hx2 => ?_⟩
      by_cases hx : x = s
      · rw [hx]
        exact Bool.eq_false_iff.mpr hs
      · exact g3 x (by omega) hx2

theorem a357_test_iff (l : List ℕ) (a p : ℕ) :
    (decide p.Prime && !(l.contains (a * p))) = true ↔ p.Prime ∧ a * p ∉ l := by
  simp only [List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not]

theorem a357_foldl_max : ∀ (l : List ℕ) (c : ℕ),
    c ≤ l.foldl max c ∧ ∀ x ∈ l, x ≤ l.foldl max c := by
  intro l
  induction l with
  | nil =>
    intro c
    exact ⟨le_refl c, fun x hx => absurd hx List.not_mem_nil⟩
  | cons a l ih =>
    intro c
    obtain ⟨h1, h2⟩ := ih (max c a)
    rw [List.foldl_cons]
    refine ⟨le_trans (le_max_left c a) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with hxa | hxl
    · rw [hxa]
      exact le_trans (le_max_right c a) h1
    · exact h2 x hxl

theorem a357_big_prime (M : ℕ) : ∃ p, p.Prime ∧ M < p ∧ p ≤ M.factorial + 1 := by
  have hf := Nat.factorial_pos M
  have h1 : M.factorial + 1 ≠ 1 := by omega
  have hp := Nat.minFac_prime h1
  refine ⟨Nat.minFac (M.factorial + 1), hp, ?_, Nat.minFac_le (by omega)⟩
  by_contra hle
  have hd : Nat.minFac (M.factorial + 1) ∣ M.factorial :=
    Nat.dvd_factorial hp.pos (by omega)
  have hd2 : Nat.minFac (M.factorial + 1) ∣ 1 :=
    (Nat.dvd_add_right hd).1 (Nat.minFac_dvd _)
  exact hp.one_lt.ne' (Nat.dvd_one.1 hd2)

/-! ### Layer 1: the list `history` -/

theorem a357_hist_succ (n : ℕ) : history (n + 1) = baseTerm (n + 1) :: history n := rfl

theorem a357_bt_zero : baseTerm 0 = 0 := rfl

theorem a357_mem_hist (x : ℕ) : ∀ n, x ∈ history n ↔ ∃ i, i ≤ n ∧ baseTerm i = x := by
  intro n
  induction n with
  | zero =>
    have h0 : history 0 = [0] := rfl
    rw [h0, List.mem_singleton]
    constructor
    · intro h
      exact ⟨0, le_refl 0, by rw [a357_bt_zero, h]⟩
    · rintro ⟨i, hi, h⟩
      have hi0 : i = 0 := by omega
      rw [hi0, a357_bt_zero] at h
      exact h.symm
  | succ n ih =>
    rw [a357_hist_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_refl _, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hin : i = n + 1
      · left
        rw [← h, hin]
      · right
        exact ⟨i, by omega, h⟩

theorem a357_getD (n : ℕ) : ∀ r, r ≤ n → (history n)[n - r]?.getD 1 = baseTerm r := by
  induction n with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    rw [hr0]
    rfl
  | succ n ih =>
    intro r hr
    rw [a357_hist_succ]
    by_cases h : r = n + 1
    · rw [h, Nat.sub_self]
      rfl
    · have e : n + 1 - r = (n - r) + 1 := by omega
      rw [e, List.getElem?_cons_succ]
      exact ih r (by omega)

theorem a357_bt_succ (n : ℕ) : baseTerm (n + 1) =
    if n + 1 = 2 ^ (n + 1).log2 then n + 1 else
      (history n)[n - (2 * 2 ^ (n + 1).log2 - (n + 1))]?.getD 1 *
        firstPassing (fun p => decide p.Prime &&
          !((history n).contains ((history n)[n - (2 * 2 ^ (n + 1).log2 - (n + 1))]?.getD 1 * p)))
          (((history n).foldl max 3).factorial + 1) 3 := rfl

theorem a357_bt_pow (k : ℕ) : baseTerm (2 ^ k) = 2 ^ k := by
  have hpos := Nat.two_pow_pos k
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 1 := ⟨2 ^ k - 1, by omega⟩
  have hlt : n + 1 < 2 ^ (k + 1) := by
    rw [← hn]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlog : (n + 1).log2 = k := (Nat.log2_eq_iff (by omega)).2 ⟨hn.le, hlt⟩
  rw [hn]
  have hb := a357_bt_succ n
  rw [hlog, if_pos hn.symm] at hb
  exact hb

theorem a357_rec (k m : ℕ) (h1 : 2 ^ k < m) (h2 : m < 2 ^ (k + 1))
    (hpos : 1 ≤ baseTerm (2 ^ (k + 1) - m)) :
    ∃ P, P.Prime ∧ 3 ≤ P ∧ baseTerm m = baseTerm (2 ^ (k + 1) - m) * P ∧
      (∀ i, i < m → baseTerm i ≠ baseTerm (2 ^ (k + 1) - m) * P) ∧
      ∀ x, x.Prime → 3 ≤ x → x < P →
        ∃ i, i < m ∧ baseTerm i = baseTerm (2 ^ (k + 1) - m) * x := by
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [hn] at h1 h2 hpos ⊢
  have e2 : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
  have hlog : (n + 1).log2 = k := (Nat.log2_eq_iff (by omega)).2 ⟨h1.le, h2⟩
  have hne : ¬ (n + 1 = 2 ^ k) := by omega
  have hr : 2 ^ (k + 1) - (n + 1) ≤ n := by omega
  have hb := a357_bt_succ n
  rw [hlog, if_neg hne, e2, a357_getD n _ hr] at hb
  obtain ⟨a, ha⟩ : ∃ a, a = baseTerm (2 ^ (k + 1) - (n + 1)) := ⟨_, rfl⟩
  rw [← ha] at hb hpos ⊢
  obtain ⟨hM0, hM⟩ := a357_foldl_max (history n) 3
  obtain ⟨p0, hp0, hp0M, hp0le⟩ := a357_big_prime ((history n).foldl max 3)
  have hex : ∃ p, 3 ≤ p ∧ p < 3 + (((history n).foldl max 3).factorial + 1) ∧
      (fun p => decide p.Prime && !((history n).contains (a * p))) p = true := by
    refine ⟨p0, by omega, by omega, ?_⟩
    refine (a357_test_iff (history n) a p0).2 ⟨hp0, fun hmem => ?_⟩
    have hle1 := hM _ hmem
    have hle2 : p0 ≤ a * p0 := Nat.le_mul_of_pos_left p0 hpos
    omega
  obtain ⟨g1, g2, g3⟩ := a357_fp_spec _ _ 3 hex
  have g1' := (a357_test_iff (history n) a _).1 g1
  refine ⟨_, g1'.1, g2, hb, ?_, ?_⟩
  · intro i hi hEq
    exact g1'.2 ((a357_mem_hist _ n).2 ⟨i, by omega, hEq⟩)
  · intro x hx h3 hlt
    have hf := g3 x h3 hlt
    by_contra hcon
    have ht : (decide x.Prime && !((history n).contains (a * x))) = true := by
      refine (a357_test_iff (history n) a x).2 ⟨hx, fun hmem => hcon ?_⟩
      obtain ⟨i, hi, he⟩ := (a357_mem_hist _ n).1 hmem
      exact ⟨i, by omega, he⟩
    rw [hf] at ht
    exact Bool.false_ne_true ht

/-! ### Layer 2: positivity and classification of entries -/

theorem a357_block (m : ℕ) (hm : 1 ≤ m) : ∃ k, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) :=
  ⟨m.log2, Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

theorem a357_pos : ∀ m, 1 ≤ m → 1 ≤ baseTerm m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨k, h1, h2⟩ := a357_block m hm
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rcases Nat.lt_or_ge (2 ^ k) m with h | h
    · have hp := ih (2 ^ (k + 1) - m) (by omega) (by omega)
      obtain ⟨P, hP, hP3, hb, -, -⟩ := a357_rec k m h h2 hp
      rw [hb]
      exact Nat.mul_pos hp (by omega)
    · have hmk : m = 2 ^ k := by omega
      rw [hmk, a357_bt_pow]
      exact Nat.two_pow_pos k

theorem a357_rec' (k m : ℕ) (h1 : 2 ^ k < m) (h2 : m < 2 ^ (k + 1)) :
    ∃ P, P.Prime ∧ 3 ≤ P ∧ baseTerm m = baseTerm (2 ^ (k + 1) - m) * P ∧
      (∀ i, i < m → baseTerm i ≠ baseTerm (2 ^ (k + 1) - m) * P) ∧
      ∀ x, x.Prime → 3 ≤ x → x < P →
        ∃ i, i < m ∧ baseTerm i = baseTerm (2 ^ (k + 1) - m) * x :=
  a357_rec k m h1 h2 (a357_pos _ (by omega))

theorem a357_eq_one (m : ℕ) (hm : 1 ≤ m) (h : baseTerm m = 1) : m = 1 := by
  obtain ⟨k, h1, h2⟩ := a357_block m hm
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rcases Nat.lt_or_ge (2 ^ k) m with h3 | h3
  · obtain ⟨P, hP, hP3, hb, -, -⟩ := a357_rec' k m h3 h2
    have hp := a357_pos (2 ^ (k + 1) - m) (by omega)
    rw [hb] at h
    have h4 : P ≤ baseTerm (2 ^ (k + 1) - m) * P := Nat.le_mul_of_pos_left P hp
    omega
  · have hmk : m = 2 ^ k := by omega
    rw [hmk, a357_bt_pow] at h
    rw [hmk, h]

theorem a357_prime_entry (m x : ℕ) (hx : x.Prime) (hx3 : 3 ≤ x) (h : baseTerm m = x) :
    ∃ i, m + 1 = 2 ^ (i + 2) := by
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, a357_bt_zero] at h
    omega
  obtain ⟨k, h1, h2⟩ := a357_block m hm
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rcases Nat.lt_or_ge (2 ^ k) m with h3 | h3
  · obtain ⟨P, hP, hP3, hb, -, -⟩ := a357_rec' k m h3 h2
    rw [hb] at h
    have hdiv : P ∣ x := ⟨baseTerm (2 ^ (k + 1) - m), by rw [← h]; ring⟩
    have hPx : P = x := (Nat.prime_dvd_prime_iff_eq hP hx).1 hdiv
    have ha : baseTerm (2 ^ (k + 1) - m) = 1 := by
      have h5 : baseTerm (2 ^ (k + 1) - m) * P = 1 * P := by rw [h, one_mul, hPx]
      exact Nat.eq_of_mul_eq_mul_right hP.pos h5
    have hr := a357_eq_one _ (by omega) ha
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk00 : k = 0 := by omega
      rw [hk00] at h3 h2
      have e3 : (2 : ℕ) ^ 0 = 1 := rfl
      have e4 : (2 : ℕ) ^ (0 + 1) = 2 := rfl
      omega
    refine ⟨k - 1, ?_⟩
    have e5 : k - 1 + 2 = k + 1 := by omega
    rw [e5]
    omega
  · have hmk : m = 2 ^ k := by omega
    rw [hmk, a357_bt_pow] at h
    exfalso
    have hd : x ∣ 2 ^ k := ⟨1, by rw [h, mul_one]⟩
    have hle := Nat.le_of_dvd (by norm_num) (hx.dvd_of_dvd_pow hd)
    omega

theorem a357_semi_entry (m x y : ℕ) (hx : x.Prime) (hx3 : 3 ≤ x) (hy : y.Prime) (hy3 : 3 ≤ y)
    (h : baseTerm m = x * y) : ∃ R v, v ≤ R ∧ m + 2 ^ (v + 2) = 2 ^ (R + 3) + 1 := by
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, a357_bt_zero] at h
    have hxy := Nat.mul_pos hx.pos hy.pos
    omega
  obtain ⟨k, h1, h2⟩ := a357_block m hm
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rcases Nat.lt_or_ge (2 ^ k) m with h3 | h3
  · obtain ⟨P, hP, hP3, hb, -, -⟩ := a357_rec' k m h3 h2
    rw [hb] at h
    have hdiv : P ∣ x * y := ⟨baseTerm (2 ^ (k + 1) - m), by rw [← h]; ring⟩
    have ha : ∃ z, z.Prime ∧ 3 ≤ z ∧ baseTerm (2 ^ (k + 1) - m) = z := by
      rcases (Nat.Prime.dvd_mul hP).1 hdiv with hd | hd
      · have hPx := (Nat.prime_dvd_prime_iff_eq hP hx).1 hd
        refine ⟨y, hy, hy3, Nat.eq_of_mul_eq_mul_right hP.pos ?_⟩
        rw [h, hPx]
        ring
      · have hPy := (Nat.prime_dvd_prime_iff_eq hP hy).1 hd
        refine ⟨x, hx, hx3, Nat.eq_of_mul_eq_mul_right hP.pos ?_⟩
        rw [h, hPy]
    obtain ⟨z, hz, hz3, hza⟩ := ha
    obtain ⟨v, hv⟩ := a357_prime_entry _ z hz hz3 hza
    have hle : 2 ^ (v + 2) ≤ 2 ^ k := by omega
    have hvk : v + 2 ≤ k := (Nat.pow_le_pow_iff_right (by norm_num)).1 hle
    refine ⟨k - 2, v, by omega, ?_⟩
    have e5 : k - 2 + 3 = k + 1 := by omega
    rw [e5]
    omega
  · have hmk : m = 2 ^ k := by omega
    rw [hmk, a357_bt_pow] at h
    exfalso
    have hd : x ∣ 2 ^ k := ⟨y, h⟩
    have hle := Nat.le_of_dvd (by norm_num) (hx.dvd_of_dvd_pow hd)
    omega

theorem a357_pair_eq (x y z w : ℕ) (hx : x.Prime) (hz : z.Prime) (hw : w.Prime)
    (h : x * y = z * w) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hd : x ∣ z * w := ⟨y, h.symm⟩
  rcases (Nat.Prime.dvd_mul hx).1 hd with hd1 | hd1
  · have e := (Nat.prime_dvd_prime_iff_eq hx hz).1 hd1
    refine Or.inl ⟨e, Nat.eq_of_mul_eq_mul_left hx.pos ?_⟩
    rw [h, e]
  · have e := (Nat.prime_dvd_prime_iff_eq hx hw).1 hd1
    refine Or.inr ⟨e, Nat.eq_of_mul_eq_mul_left hx.pos ?_⟩
    rw [h, e]
    ring

theorem a357_idx_lt (R v R' v' : ℕ) (hv : v ≤ R) (hv' : v' ≤ R')
    (he : R' < R ∨ (R' = R ∧ v < v')) :
    2 ^ (R' + 3) + 1 - 2 ^ (v' + 2) < 2 ^ (R + 3) + 1 - 2 ^ (v + 2) ∧
      2 ^ (v' + 2) ≤ 2 ^ (R' + 3) := by
  have h1 : 2 ^ (v + 2) ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (v' + 2) ≤ 2 ^ (R' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : 2 ^ (R + 3) = 2 * 2 ^ (R + 2) := by ring
  have e2 : 2 ^ (R' + 3) = 2 * 2 ^ (R' + 2) := by ring
  have h3 : 0 < 2 ^ (v' + 2) := Nat.two_pow_pos _
  rcases he with he | ⟨he1, he2⟩
  · have h4 : 2 ^ (R' + 3) ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor <;> omega
  · have h4 : 2 ^ (v + 2) < 2 ^ (v' + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [he1] at h2 e2 ⊢
    constructor <;> omega

/-! ### Layer 3: the pair model -/

def a357_st : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | R + 1 => if (a357_st R).1 < (a357_st R).2 then ((a357_st R).1 + 1, (a357_st R).2)
      else ((a357_st R).1, R + 1)

def a357_ch (R v : ℕ) : ℕ :=
  if (a357_st R).2 ≤ v then (a357_st R).1
  else if (a357_st R).1 < v then (a357_st R).1 + 1 else R + 1

theorem a357_st_succ (R k t : ℕ) (h : a357_st R = (k, t)) :
    a357_st (R + 1) = if k < t then (k + 1, t) else (k, R + 1) := by
  have e : a357_st (R + 1) = if (a357_st R).1 < (a357_st R).2
      then ((a357_st R).1 + 1, (a357_st R).2) else ((a357_st R).1, R + 1) := rfl
  rw [e, h]

theorem a357_ch_eq (R k t : ℕ) (h : a357_st R = (k, t)) (v : ℕ) :
    a357_ch R v = if t ≤ v then k else if k < v then k + 1 else R + 1 := by
  unfold a357_ch
  rw [h]

theorem a357_st_bd (R : ℕ) : (a357_st R).1 ≤ (a357_st R).2 ∧ (a357_st R).2 ≤ R := by
  induction R with
  | zero => exact ⟨le_refl 0, le_refl 0⟩
  | succ R ih =>
    rcases h : a357_st R with ⟨k, t⟩
    rw [h] at ih
    dsimp only at ih
    rw [a357_st_succ R k t h]
    by_cases hkt : k < t
    · rw [if_pos hkt]
      dsimp only
      omega
    · rw [if_neg hkt]
      dsimp only
      omega

theorem a357_used (R : ℕ) : ∀ i j, i ≤ j →
    ((∃ R' v, R' < R ∧ v ≤ R' ∧
        ((v = i ∧ a357_ch R' v = j) ∨ (v = j ∧ a357_ch R' v = i))) ↔
      (i < (a357_st R).1 ∧ j ≤ R) ∨ (i = (a357_st R).1 ∧ j < (a357_st R).2)) := by
  induction R with
  | zero =>
    intro i j hij
    have h0 : a357_st 0 = (0, 0) := rfl
    rw [h0]
    dsimp only
    constructor
    · rintro ⟨R', v, h, -⟩
      omega
    · intro h
      omega
  | succ R ih =>
    intro i j hij
    have hbd := a357_st_bd R
    rcases h : a357_st R with ⟨k, t⟩
    rw [h] at hbd ih
    dsimp only at hbd ih
    rw [a357_st_succ R k t h]
    have hch := a357_ch_eq R k t h
    constructor
    · rintro ⟨R', v, hR', hv, hp⟩
      by_cases hlt : R' < R
      · have hold := (ih i j hij).1 ⟨R', v, hlt, hv, hp⟩
        by_cases hkt : k < t
        · rw [if_pos hkt]
          dsimp only
          omega
        · rw [if_neg hkt]
          dsimp only
          omega
      · have hRR : R' = R := by omega
        rw [hRR] at hp hv
        rw [hch v] at hp
        by_cases hkt : k < t
        · rw [if_pos hkt]
          dsimp only
          split_ifs at hp <;> omega
        · rw [if_neg hkt]
          dsimp only
          split_ifs at hp <;> omega
    · intro hinv
      by_cases hold : (i < k ∧ j ≤ R) ∨ (i = k ∧ j < t)
      · obtain ⟨R', v, h1, h2, h3⟩ := (ih i j hij).2 hold
        exact ⟨R', v, by omega, h2, h3⟩
      · by_cases hk : k < t
        · rw [if_pos hk] at hinv
          dsimp only at hinv
          by_cases hj : j = R + 1
          · refine ⟨R, i, by omega, by omega, Or.inl ⟨rfl, ?_⟩⟩
            rw [hch i, if_neg (by omega), if_neg (by omega)]
            omega
          · refine ⟨R, j, by omega, by omega, Or.inr ⟨rfl, ?_⟩⟩
            rw [hch j]
            by_cases hi : i = k
            · rw [if_pos (by omega)]
              omega
            · rw [if_neg (by omega), if_pos (by omega)]
              omega
        · rw [if_neg hk] at hinv
          dsimp only at hinv
          by_cases hj : j = R + 1
          · refine ⟨R, i, by omega, by omega, Or.inl ⟨rfl, ?_⟩⟩
            rw [hch i, if_neg (by omega), if_neg (by omega)]
            omega
          · refine ⟨R, j, by omega, by omega, Or.inr ⟨rfl, ?_⟩⟩
            rw [hch j, if_pos (by omega)]
            omega

theorem a357_fresh (R v R' v' : ℕ) (hv : v ≤ R) (hv' : v' ≤ R')
    (he : R' < R ∨ (R' = R ∧ v < v'))
    (hp : (v' = v ∧ a357_ch R' v' = a357_ch R v) ∨
      (v' = a357_ch R v ∧ a357_ch R' v' = v)) : False := by
  have hbd := a357_st_bd R
  rcases h : a357_st R with ⟨k, t⟩
  rw [h] at hbd
  dsimp only at hbd
  have hch := a357_ch_eq R k t h
  rcases he with he | ⟨hRR, he⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = a357_ch R v := ⟨_, rfl⟩
    have hc' := hc
    rw [hch v] at hc'
    rw [← hc] at hp
    rcases Nat.le_total v c with hle | hle
    · have hu := (a357_used R v c hle).1 ⟨R', v', he, hv', hp⟩
      rw [h] at hu
      dsimp only at hu
      split_ifs at hc' <;> omega
    · have hu := (a357_used R c v hle).1 ⟨R', v', he, hv', hp.symm⟩
      rw [h] at hu
      dsimp only at hu
      split_ifs at hc' <;> omega
  · rw [hRR] at hp hv'
    rw [hch v, hch v'] at hp
    split_ifs at hp <;> omega

theorem a357_minimal (R v x : ℕ) (hv : v ≤ R) (hx : x < a357_ch R v) :
    ∃ R' v', v' ≤ R' ∧ (R' < R ∨ (R' = R ∧ v < v')) ∧
      ((v' = v ∧ a357_ch R' v' = x) ∨ (v' = x ∧ a357_ch R' v' = v)) := by
  have hbd := a357_st_bd R
  rcases h : a357_st R with ⟨k, t⟩
  rw [h] at hbd
  dsimp only at hbd
  have hch := a357_ch_eq R k t h
  rw [hch v] at hx
  by_cases hsame : v = k ∧ k < t ∧ t ≤ x
  · rw [if_neg (by omega), if_neg (by omega)] at hx
    refine ⟨R, x, by omega, Or.inr ⟨rfl, by omega⟩, Or.inr ⟨rfl, ?_⟩⟩
    rw [hch x, if_pos (by omega)]
    omega
  · rcases Nat.le_total v x with hle | hle
    · have hinv : (v < k ∧ x ≤ R) ∨ (v = k ∧ x < t) := by
        split_ifs at hx <;> omega
      obtain ⟨R', v', h1, h2, h3⟩ := (a357_used R v x hle).2 (by rw [h]; exact hinv)
      exact ⟨R', v', h2, Or.inl h1, h3⟩
    · have hinv : (x < k ∧ v ≤ R) ∨ (x = k ∧ v < t) := by
        split_ifs at hx <;> omega
      obtain ⟨R', v', h1, h2, h3⟩ := (a357_used R x v hle).2 (by rw [h]; exact hinv)
      exact ⟨R', v', h2, Or.inl h1, h3.symm⟩

/-! ### Layer 4: the parent sequence at the prime and semiprime indices -/

theorem a357_main_ind (p : ℕ → ℕ) (hmono : StrictMono p)
    (hpr : ∀ i, (p i).Prime ∧ 3 ≤ p i)
    (hsurj : ∀ x, x.Prime → 3 ≤ x → ∃ i, p i = x) :
    ∀ m, (∀ i, m + 1 = 2 ^ (i + 2) → baseTerm m = p i) ∧
      (∀ R v, v ≤ R → m + 2 ^ (v + 2) = 2 ^ (R + 3) + 1 →
        baseTerm m = p v * p (a357_ch R v)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    constructor
    · intro i hi
      have hpos := Nat.two_pow_pos i
      have e0 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
      have e1 : 2 ^ (i + 1 + 1) = 2 ^ (i + 2) := rfl
      have e1' : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
      obtain ⟨P, hP, hP3, hb, hfresh, hmin⟩ := a357_rec' (i + 1) m (by omega) (by omega)
      have hr : 2 ^ (i + 1 + 1) - m = 1 := by omega
      have b1 : baseTerm 1 = 1 := a357_bt_pow 0
      simp only [hr, b1, one_mul] at hb hfresh hmin
      rw [hb]
      obtain ⟨c, hc⟩ := hsurj P hP hP3
      rcases Nat.lt_trichotomy c i with hlt | heq | hgt
      · exfalso
        have hlt2 : 2 ^ (c + 2) < 2 ^ (i + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hpc := Nat.two_pow_pos (c + 2)
        have hq := (ih (2 ^ (c + 2) - 1) (by omega)).1 c (by omega)
        exact hfresh (2 ^ (c + 2) - 1) (by omega) (by rw [hq, hc])
      · rw [← hc, heq]
      · exfalso
        have hlt : p i < P := by
          rw [← hc]
          exact hmono hgt
        obtain ⟨m0, hm0, hbm0⟩ := hmin (p i) (hpr i).1 (hpr i).2 hlt
        obtain ⟨j, hj⟩ := a357_prime_entry m0 (p i) (hpr i).1 (hpr i).2 hbm0
        have hq := (ih m0 hm0).1 j hj
        have hji : j = i := hmono.injective (by rw [← hq, hbm0])
        rw [hji] at hj
        omega
    · intro R v hv hi
      have hle : 2 ^ (v + 2) ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e1 : 2 ^ (R + 3) = 2 * 2 ^ (R + 2) := by ring
      have e1' : 2 ^ (R + 2 + 1) = 2 ^ (R + 3) := rfl
      have hpv := Nat.two_pow_pos v
      have e4 : 2 ^ (v + 2) = 4 * 2 ^ v := by ring
      obtain ⟨P, hP, hP3, hb, hfresh, hmin⟩ := a357_rec' (R + 2) m (by omega) (by omega)
      have hr : 2 ^ (R + 2 + 1) - m = 2 ^ (v + 2) - 1 := by omega
      have hq := (ih (2 ^ (v + 2) - 1) (by omega)).1 v (by omega)
      rw [hr, hq] at hb hfresh hmin
      rw [hb]
      obtain ⟨c, hc⟩ := hsurj P hP hP3
      rw [← hc] at hfresh hmin ⊢
      rcases Nat.lt_trichotomy c (a357_ch R v) with hlt | heq | hgt
      · exfalso
        obtain ⟨R', v', hv', he, hpair⟩ := a357_minimal R v c hv hlt
        obtain ⟨hidx1, hidx2⟩ := a357_idx_lt R v R' v' hv hv' he
        have hm' : 2 ^ (R' + 3) + 1 - 2 ^ (v' + 2) < m := by omega
        have hbm' := (ih _ hm').2 R' v' hv' (by omega)
        refine hfresh _ hm' ?_
        rw [hbm']
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, h1]
        · rw [h2, h1]
          exact Nat.mul_comm _ _
      · rw [heq]
      · exfalso
        obtain ⟨m0, hm0, hbm0⟩ := hmin (p (a357_ch R v)) (hpr _).1 (hpr _).2 (hmono hgt)
        obtain ⟨R', v', hv', hi'⟩ := a357_semi_entry m0 _ _ (hpr v).1 (hpr v).2
          (hpr _).1 (hpr _).2 hbm0
        have hbm0' := (ih m0 hm0).2 R' v' hv' hi'
        rw [hbm0] at hbm0'
        have hpair := a357_pair_eq _ _ _ _ (hpr v).1 (hpr v').1 (hpr _).1 hbm0'
        have he : R' < R ∨ (R' = R ∧ v < v') := by
          by_contra hne
          have htri : R < R' ∨ (R = R' ∧ v' < v) ∨ (R = R' ∧ v' = v) := by omega
          rcases htri with h | h | h
          · have hlt := (a357_idx_lt R' v' R v hv' hv (Or.inl h)).1
            omega
          · have hlt := (a357_idx_lt R' v' R v hv' hv (Or.inr ⟨h.1, h.2⟩)).1
            omega
          · rw [← h.1, h.2] at hi'
            omega
        refine a357_fresh R v R' v' hv hv' he ?_
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hmono.injective h1).symm, (hmono.injective h2).symm⟩
        · exact Or.inr ⟨(hmono.injective h2).symm, (hmono.injective h1).symm⟩

theorem a357_term (p : ℕ → ℕ) (hmono : StrictMono p)
    (hpr : ∀ i, (p i).Prime ∧ 3 ≤ p i)
    (hsurj : ∀ x, x.Prime → 3 ≤ x → ∃ i, p i = x) (R : ℕ) :
    term (R + 2) = p (a357_st R).1 := by
  have key := a357_main_ind p hmono hpr hsurj
  have e1 : 2 ^ (R + 3) = 2 * 2 ^ (R + 2) := by ring
  have hpos := Nat.two_pow_pos (R + 2)
  have h1 := (key (2 ^ (R + 2) - 1)).1 R (by omega)
  have h2 := (key (2 ^ (R + 2) + 1)).2 R R (le_refl R) (by omega)
  have hch : a357_ch R R = (a357_st R).1 := by
    unfold a357_ch
    rw [if_pos (a357_st_bd R).2]
  show baseTerm (2 ^ (R + 2) + 1) / baseTerm (2 ^ (R + 2) - 1) = p (a357_st R).1
  rw [h1, h2, hch]
  exact Nat.mul_div_cancel_left _ (hpr R).1.pos

/-! ### Layer 5: the block pattern -/

theorem a357_st_run (B T : ℕ) (h : a357_st B = (T, T)) :
    ∀ i, T + i ≤ B + 1 → a357_st (B + 1 + i) = (T + i, B + 1) := by
  intro i
  induction i with
  | zero =>
    intro _
    show a357_st (B + 1) = (T, B + 1)
    rw [a357_st_succ B T T h, if_neg (lt_irrefl T)]
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    show a357_st (B + 1 + i + 1) = (T + i + 1, B + 1)
    rw [a357_st_succ _ _ _ hprev, if_pos (by omega)]

theorem a357_bs_succ (j : ℕ) : blockStart 0 (j + 1) = blockStart 0 j + (2 + j) := by
  unfold blockStart
  rw [Finset.sum_range_succ]
  omega

theorem a357_ps_succ (j : ℕ) : primeStart 0 (j + 1) = primeStart 0 j + (1 + j) := by
  unfold primeStart
  rw [Finset.sum_range_succ]

theorem a357_blocks (j : ℕ) : blockStart 0 j = primeStart 0 j + j + 2 ∧
    a357_st (primeStart 0 j + j) = (primeStart 0 j, primeStart 0 j) := by
  induction j with
  | zero =>
    have hp : primeStart 0 0 = 0 := by
      unfold primeStart
      rw [Finset.sum_range_zero]
    have hb : blockStart 0 0 = 2 := by
      unfold blockStart
      rw [Finset.sum_range_zero, Nat.add_zero]
    rw [hp, hb]
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [a357_bs_succ, a357_ps_succ]
    refine ⟨by omega, ?_⟩
    have hrun := a357_st_run _ _ h2 (j + 1) (by omega)
    have e2 : primeStart 0 j + (1 + j) = primeStart 0 j + (j + 1) := by omega
    have e3 : primeStart 0 j + j + 1 = primeStart 0 j + (j + 1) := by omega
    rw [e3] at hrun
    rw [e2]
    exact hrun

end OeisA357057Corrected

open scoped BigOperators in
open OMA.S_oeis_a357057 OeisA357057Corrected OMA.S_oeis_a357057 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357057.main := by
  have hinf : ({q : ℕ | q.Prime ∧ 2 < q} : Set ℕ).Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨b, hb⟩
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (b + 3)
    have hmem : q ∈ ({q : ℕ | q.Prime ∧ 2 < q} : Set ℕ) := ⟨hq2, by omega⟩
    have hqb := hb hmem
    omega
  have hmono := Nat.nth_strictMono hinf
  have hrange := Nat.range_nth_of_infinite hinf
  have hpr : ∀ i, (Nat.nth (fun q : ℕ => q.Prime ∧ 2 < q) i).Prime ∧
      3 ≤ Nat.nth (fun q : ℕ => q.Prime ∧ 2 < q) i := by
    intro i
    have hmem := Nat.nth_mem_of_infinite hinf i
    exact ⟨hmem.1, hmem.2⟩
  have hsurj : ∀ x, x.Prime → 3 ≤ x → ∃ i, Nat.nth (fun q : ℕ => q.Prime ∧ 2 < q) i = x := by
    intro x hx hx3
    have hmem : x ∈ Set.range (Nat.nth (fun q : ℕ => q.Prime ∧ 2 < q)) := by
      rw [hrange]
      exact ⟨hx, hx3⟩
    exact hmem
  refine ⟨0, Nat.nth (fun q : ℕ => q.Prime ∧ 2 < q), hmono, hrange, ?_⟩
  intro j
  obtain ⟨h1, h2⟩ := a357_blocks j
  have hT := a357_term _ hmono hpr hsurj
  have hrun := a357_st_run _ _ h2
  refine ⟨?_, ?_, ?_⟩
  · have e := hT (primeStart 0 j + j)
    rw [h2] at e
    rw [h1]
    exact e
  · have e := hT (primeStart 0 j + j + 1 + 0)
    rw [hrun 0 (by omega)] at e
    rw [h1]
    exact e
  · intro t ht
    have e := hT (primeStart 0 j + j + 1 + (1 + t))
    rw [hrun (1 + t) (by omega)] at e
    have e1 : primeStart 0 j + j + 2 + 2 + t = primeStart 0 j + j + 1 + (1 + t) + 2 := by omega
    have e2 : primeStart 0 j + 1 + t = primeStart 0 j + (1 + t) := by omega
    rw [h1, e1, e2]
    exact e
