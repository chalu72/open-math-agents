import OMAStatements.S_oeis_a285697

import Mathlib

/-!
# OEIS A285697: p/n -> 2, and -1/2 < 2 - p/n < 1/3 for n >= 5

Four passes send the block C_j = 01 (011)^j 000 to C_1 C_(j+2); word(4k+3) = P_k C_(2k+1) with P_(k+1) = P_k C_(2k+1) P_k.
With h(u) = 2 * ones(u) - length(u), every prefix in front of a 1 has -2k - 1 <= h <= 0 (logarithmic deviation).
-/

namespace A285697Corrected
open OMA.S_oeis_a285697

theorem p42_s00 (t : List Bool) :
    scan (false :: false :: t) = true :: false :: false :: false :: scan t := by
  rw [scan]

theorem p42_s10 (t : List Bool) : scan (true :: false :: t) = false :: true :: scan t := by
  rw [scan]

theorem p42_sb1 (b : Bool) (t : List Bool) : scan (b :: true :: t) = b :: scan (true :: t) := by
  cases b <;> rw [scan]

def p42r110 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => true :: true :: false :: p42r110 j t

def p42r101 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => true :: false :: true :: p42r101 j t

def p42r011 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => false :: true :: true :: p42r011 j t

def p42B (j : ℕ) (t : List Bool) : List Bool := false :: p42r110 j (false :: false :: t)

def p42C (j : ℕ) (t : List Bool) : List Bool :=
  false :: true :: p42r011 j (false :: false :: false :: t)

def p42D (j : ℕ) (t : List Bool) : List Bool :=
  false :: false :: p42r110 j (true :: true :: false :: false :: false :: t)

def p42E (j : ℕ) (t : List Bool) : List Bool :=
  true :: false :: false :: false :: true :: false ::
    p42r110 j (true :: true :: false :: false :: false :: t)

theorem p42_sh1 : ∀ (j : ℕ) (s : List Bool), p42r101 j (true :: s) = true :: p42r011 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p42r101, p42r011, ih]

theorem p42_sh2 : ∀ (j : ℕ) (s : List Bool), p42r110 j (true :: s) = true :: p42r101 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p42r110, p42r101, ih]

theorem p42_sh3 : ∀ (j : ℕ) (s : List Bool),
    p42r110 j (true :: true :: false :: s) = true :: true :: false :: p42r110 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p42r110, ih]

theorem p42_LA : ∀ (j : ℕ) (t : List Bool), scan (p42r110 j (false :: false :: t)) =
    p42r101 j (true :: false :: false :: false :: scan t) := by
  intro j
  induction j with
  | zero => intro t; exact p42_s00 t
  | succ j ih => intro t; simp only [p42r110, p42r101, p42_sb1, p42_s10, ih]

theorem p42_LB : ∀ (j : ℕ) (t : List Bool),
    scan (true :: p42r011 j (false :: false :: false :: t)) =
    false :: true :: p42r101 j (true :: false :: false :: false :: scan t) := by
  intro j
  induction j with
  | zero => intro t; simp only [p42r011, p42r101, p42_s10, p42_s00]
  | succ j ih => intro t; simp only [p42r011, p42r101, p42_sb1, p42_s10, ih]

theorem p42_LC : ∀ (j : ℕ) (t : List Bool),
    scan (p42r110 j (true :: true :: false :: false :: false :: t)) =
    true :: false :: p42r110 j (true :: true :: false :: false :: false :: scan t) := by
  intro j
  induction j with
  | zero => intro t; simp only [p42r110, p42_sb1, p42_s10, p42_s00]
  | succ j ih => intro t; simp only [p42r110, p42_sb1, p42_s10, ih]

theorem p42_S1 (j : ℕ) (t : List Bool) : scan (p42B (j + 1) t) = p42C (j + 1) (scan t) := by
  simp only [p42B, p42C, p42r110, p42r011, p42_sb1, p42_s10, p42_LA, p42_sh1]

theorem p42_S2 (j : ℕ) (t : List Bool) : scan (p42C j t) = p42D j (scan t) := by
  simp only [p42C, p42D, p42_sb1, p42_LB, p42_sh2]

theorem p42_S3 (j : ℕ) (t : List Bool) : scan (p42D j t) = p42E j (scan t) := by
  simp only [p42D, p42E, p42_s00, p42_LC]

theorem p42_S4 (j : ℕ) (t : List Bool) :
    scan (p42E j t) = p42B 1 (p42B (j + 2) (scan t)) := by
  simp only [p42E, p42_s10, p42_s00, p42_LC]
  simp only [p42B, p42r110, p42_sh3]

def p42F (t : List Bool) : List Bool := scan (scan (scan (scan t)))

theorem p42_FC (j : ℕ) (t : List Bool) :
    p42F (p42C (j + 1) t) = p42C 1 (p42C (j + 3) (p42F t)) := by
  show scan (scan (scan (scan (p42C (j + 1) t)))) =
    p42C 1 (p42C (j + 3) (scan (scan (scan (scan t)))))
  rw [p42_S2, p42_S3, p42_S4]
  exact (p42_S1 0 _).trans (congrArg (p42C 1) (p42_S1 (j + 2) _))

def p42P : ℕ → List Bool → List Bool
  | 0, t => t
  | k + 1, t => p42P k (p42C (2 * k + 1) (p42P k t))

theorem p42_FP : ∀ (k j : ℕ) (t : List Bool),
    p42F (p42P k (p42C (j + 1) t)) = p42P (k + 1) (p42C (j + 3) (p42F t)) := by
  intro k
  induction k with
  | zero => intro j t; exact p42_FC j t
  | succ k ih =>
    intro j t
    show p42F (p42P k (p42C (2 * k + 1) (p42P k (p42C (j + 1) t)))) =
      p42P (k + 1) (p42C (2 * k + 3) (p42P (k + 1) (p42C (j + 3) (p42F t))))
    rw [ih (2 * k), ih j]

theorem p42_word : ∀ k : ℕ, word (4 * k + 3) = p42P k (p42C (2 * k + 1) []) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show p42F (word (4 * k + 3)) = p42P (k + 1) (p42C (2 * k + 3) (p42F []))
    rw [ih, p42_FP k (2 * k) []]

theorem p42_r011_app : ∀ (j : ℕ) (t : List Bool), p42r011 j t = p42r011 j [] ++ t := by
  intro j
  induction j with
  | zero => intro t; rfl
  | succ j ih =>
    intro t
    show false :: true :: true :: p42r011 j t = false :: true :: true :: (p42r011 j [] ++ t)
    rw [ih t]

theorem p42_C_app (j : ℕ) (t : List Bool) : p42C j t = p42C j [] ++ t := by
  unfold p42C
  rw [p42_r011_app j (false :: false :: false :: t), p42_r011_app j [false, false, false]]
  simp

theorem p42_P_app : ∀ (k : ℕ) (t : List Bool), p42P k t = p42P k [] ++ t := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    show p42P k (p42C (2 * k + 1) (p42P k t)) = p42P k (p42C (2 * k + 1) (p42P k [])) ++ t
    rw [ih (p42C (2 * k + 1) (p42P k t)), ih (p42C (2 * k + 1) (p42P k [])),
      p42_C_app (2 * k + 1) (p42P k t), p42_C_app (2 * k + 1) (p42P k []), ih t]
    simp

theorem p42_PC_app (k j : ℕ) (t : List Bool) :
    p42P k (p42C j t) = p42P k (p42C j []) ++ t := by
  rw [p42_P_app k (p42C j t), p42_P_app k (p42C j []), p42_C_app j t]
  simp

theorem p42_chain (k : ℕ) :
    word (4 * (k + 1) + 3) = word (4 * k + 3) ++ p42P k (p42C (2 * k + 3) []) := by
  rw [p42_word (k + 1), p42_word k]
  exact p42_PC_app k (2 * k + 1) _

theorem p42_r011_cnt : ∀ (j : ℕ) (t : List Bool),
    (p42r011 j t).count true = 2 * j + t.count true := by
  intro j
  induction j with
  | zero => intro t; show t.count true = 2 * 0 + t.count true; omega
  | succ j ih =>
    intro t
    show (false :: true :: true :: p42r011 j t).count true = 2 * (j + 1) + t.count true
    rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.count_cons_self, ih]
    omega

theorem p42_C_cnt (j : ℕ) (t : List Bool) :
    (p42C j t).count true = 2 * j + 1 + t.count true := by
  unfold p42C
  rw [List.count_cons_of_ne (by decide), List.count_cons_self, p42_r011_cnt,
    List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide),
    List.count_cons_of_ne (by decide)]
  omega

theorem p42_P_cnt : ∀ (k : ℕ) (t : List Bool),
    (p42P k t).count true + 4 * k + 7 = 7 * 2 ^ k + t.count true := by
  intro k
  induction k with
  | zero =>
    intro t
    show t.count true + 4 * 0 + 7 = 7 * 2 ^ 0 + t.count true
    rw [pow_zero]
    omega
  | succ k ih =>
    intro t
    show (p42P k (p42C (2 * k + 1) (p42P k t))).count true + 4 * (k + 1) + 7 =
      7 * 2 ^ (k + 1) + t.count true
    have h1 := ih (p42C (2 * k + 1) (p42P k t))
    have h2 := ih t
    rw [p42_C_cnt] at h1
    have h3 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h3]
    omega

theorem p42_word_cnt (k : ℕ) : (word (4 * k + 3)).count true + 4 = 7 * 2 ^ k := by
  have h := p42_P_cnt k (p42C (2 * k + 1) [])
  rw [p42_C_cnt, List.count_nil] at h
  rw [p42_word]
  omega

def p42G : ℤ → ℤ → List Bool → Prop
  | _, _, [] => True
  | a, lo, true :: w => lo ≤ a ∧ a ≤ 0 ∧ p42G (a + 1) lo w
  | a, lo, false :: w => p42G (a - 1) lo w

theorem p42_G_r011 : ∀ (j : ℕ) (a lo : ℤ) (t : List Bool), lo ≤ a - 1 → a + j - 1 ≤ 0 →
    p42G (a + j) lo t → p42G a lo (p42r011 j t) := by
  intro j
  induction j with
  | zero => intro a lo t _ _ h; simpa [p42r011] using h
  | succ j ih =>
    intro a lo t h1 h2 h3
    push_cast at h2 h3
    have e : a - 1 + 1 + 1 + (j : ℤ) = a + ((j : ℤ) + 1) := by ring
    have h4 : p42G (a - 1 + 1 + 1) lo (p42r011 j t) :=
      ih (a - 1 + 1 + 1) lo t (by omega) (by omega) (by rw [e]; exact h3)
    show lo ≤ a - 1 ∧ a - 1 ≤ 0 ∧ lo ≤ a - 1 + 1 ∧ a - 1 + 1 ≤ 0 ∧
      p42G (a - 1 + 1 + 1) lo (p42r011 j t)
    exact ⟨by omega, by omega, by omega, by omega, h4⟩

theorem p42_G_C (j : ℕ) (a lo : ℤ) (t : List Bool) (h1 : lo ≤ a - 1) (h2 : a + j - 1 ≤ 0)
    (h3 : p42G (a + j - 3) lo t) : p42G a lo (p42C j t) := by
  show lo ≤ a - 1 ∧ a - 1 ≤ 0 ∧
    p42G (a - 1 + 1) lo (p42r011 j (false :: false :: false :: t))
  refine ⟨h1, by omega, p42_G_r011 j (a - 1 + 1) lo _ (by omega) (by omega) ?_⟩
  show p42G (a - 1 + 1 + j - 1 - 1 - 1) lo t
  have e : a - 1 + 1 + (j : ℤ) - 1 - 1 - 1 = a + j - 3 := by ring
  rw [e]
  exact h3

theorem p42_G_P : ∀ (k : ℕ) (a lo : ℤ) (t : List Bool), a ≤ 0 → lo ≤ a - 2 * k - 1 →
    p42G (a - 2 * k) lo t → p42G a lo (p42P k t) := by
  intro k
  induction k with
  | zero => intro a lo t _ _ h; simpa [p42P] using h
  | succ k ih =>
    intro a lo t h1 h2 h3
    push_cast at h2 h3
    show p42G a lo (p42P k (p42C (2 * k + 1) (p42P k t)))
    apply ih a lo _ h1 (by omega)
    apply p42_G_C (2 * k + 1) (a - 2 * k) lo _ (by omega) (by push_cast; omega)
    have e : a - 2 * (k : ℤ) + ((2 * k + 1 : ℕ) : ℤ) - 3 = a - 2 := by push_cast; ring
    rw [e]
    apply ih (a - 2) lo t (by omega) (by omega)
    have e2 : a - 2 - 2 * (k : ℤ) = a - 2 * ((k : ℤ) + 1) := by ring
    rw [e2]
    exact h3

theorem p42_G_W (k : ℕ) : p42G 0 (-(2 * (k : ℤ)) - 1) (p42P k (p42C (2 * k + 1) [])) := by
  apply p42_G_P k 0 _ _ (le_refl 0) (by omega)
  apply p42_G_C (2 * k + 1) _ _ _ (by omega) (by push_cast; omega)
  exact True.intro

theorem p42_G_ex : ∀ (u v : List Bool) (a lo : ℤ), p42G a lo (u ++ true :: v) →
    lo ≤ a + 2 * (u.count true : ℤ) - u.length ∧
      a + 2 * (u.count true : ℤ) - u.length ≤ 0 := by
  intro u
  induction u with
  | nil =>
    intro v a lo h
    have h' : lo ≤ a ∧ a ≤ 0 ∧ p42G (a + 1) lo v := h
    simp only [List.count_nil, List.length_nil, Nat.cast_zero]
    constructor <;> omega
  | cons b u ih =>
    intro v a lo h
    cases b with
    | true =>
      have h' : lo ≤ a ∧ a ≤ 0 ∧ p42G (a + 1) lo (u ++ true :: v) := h
      have h2 := ih v (a + 1) lo h'.2.2
      rw [List.count_cons_self, List.length_cons]
      push_cast
      constructor <;> omega
    | false =>
      have h' : p42G (a - 1) lo (u ++ true :: v) := h
      have h2 := ih v (a - 1) lo h'
      rw [List.count_cons_of_ne (by decide), List.length_cons]
      push_cast
      constructor <;> omega

theorem p42_bnd (k : ℕ) (u v : List Bool) (e : word (4 * k + 3) = u ++ true :: v) :
    u.length ≤ 2 * u.count true + 2 * k + 1 ∧ 2 * u.count true ≤ u.length := by
  have h := p42_G_W k
  rw [← p42_word k, e] at h
  have h2 := p42_G_ex u v 0 _ h
  constructor <;> omega

theorem p42_key : ∀ (k : ℕ) (u v : List Bool), word (4 * k + 3) = u ++ true :: v →
    ∃ j : ℕ, 7 * 2 ^ j ≤ 2 * (u.count true + 4) ∧ u.length ≤ 2 * u.count true + 2 * j + 1 ∧
      2 * u.count true ≤ u.length := by
  intro k
  induction k with
  | zero =>
    intro u v e
    have h := p42_bnd 0 u v e
    have e0 : 7 * 2 ^ 0 ≤ 2 * (u.count true + 4) := by rw [pow_zero]; omega
    exact ⟨0, e0, h.1, h.2⟩
  | succ k ih =>
    intro u v e
    have hb := p42_bnd (k + 1) u v e
    have hc := p42_word_cnt k
    rw [p42_chain k] at e
    have big : 7 * (2 ^ k * 2) ≤ 2 * (u.count true + 4) →
        ∃ j : ℕ, 7 * 2 ^ j ≤ 2 * (u.count true + 4) ∧ u.length ≤ 2 * u.count true + 2 * j + 1 ∧
          2 * u.count true ≤ u.length := fun hh => ⟨k + 1, by rw [pow_succ]; exact hh, hb.1, hb.2⟩
    rcases List.append_eq_append_iff.mp e with ⟨a', hu, _⟩ | ⟨c', hw, hv⟩
    · apply big
      rw [hu, List.count_append]
      omega
    · cases c' with
      | nil =>
        apply big
        rw [List.append_nil] at hw
        rw [← hw]
        omega
      | cons c cs =>
        rw [List.cons_append] at hv
        injection hv with q1 q2
        subst q1
        exact ih u cs hw

theorem p42_pow : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem p42_ar (j n : ℕ) (h : 7 * 2 ^ j ≤ 2 * (n + 3)) (hn : 5 ≤ n) : 4 * j < n := by
  rcases j with _ | _ | j
  · omega
  · omega
  · have h1 := p42_pow j
    have h2 : (2 : ℕ) ^ (j + 1 + 1) = 4 * 2 ^ j := by ring
    rw [h2] at h
    omega

theorem p42_sq : ∀ j : ℕ, (j + 3) * (j + 3) ≤ 9 * 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; nlinarith [ih, Nat.zero_le (j * j)]

end A285697Corrected

open OMA.S_oeis_a285697 A285697Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a285697.main := by
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (24 / (ε * ε))
    refine ⟨N + 3, fun n p hn ho => ?_⟩
    obtain ⟨k, u, v, e, hn', hp'⟩ := ho
    obtain ⟨j, k1, k2, k3⟩ := p42_key k u v e
    have f2 : p ≤ 2 * n + 2 * j := by omega
    have f3 : 2 * n ≤ p + 1 := by omega
    have f4 : (j + 3) * (j + 3) ≤ 3 * (n + 3) := le_trans (p42_sq j) (by omega)
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c2 : (p : ℝ) ≤ 2 * n + 2 * j := by exact_mod_cast f2
    have c3 : (2 : ℝ) * n ≤ p + 1 := by exact_mod_cast f3
    have c4 : ((j : ℝ) + 3) * ((j : ℝ) + 3) ≤ 3 * ((n : ℝ) + 3) := by exact_mod_cast f4
    have hNn : (N : ℝ) + 3 ≤ n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have he : (0 : ℝ) < ε * ε := by positivity
    rw [div_lt_iff₀ he] at hN
    have h24 : 24 < (n : ℝ) * (ε * ε) :=
      lt_of_lt_of_le hN (mul_le_mul_of_nonneg_right (by linarith) he.le)
    have h24n := mul_lt_mul_of_pos_right h24 hpos
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hJ : 2 * ((j : ℝ) + 3) < ε * n := by
      by_contra hh
      have hh' : ε * (n : ℝ) ≤ 2 * ((j : ℝ) + 3) := not_lt.mp hh
      have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ ε * n) hh'
      nlinarith [hsq, c4, h24n, hNn, hN0]
    rw [abs_lt]
    constructor
    · have h := (lt_div_iff₀ hpos).mpr
        (by nlinarith [hJ, c3, hj0] : (2 - ε) * (n : ℝ) < (p : ℝ))
      linarith
    · have h := (div_lt_iff₀ hpos).mpr
        (by nlinarith [hJ, c2, hj0] : (p : ℝ) < (2 + ε) * (n : ℝ))
      linarith
  · intro n p hn ho
    obtain ⟨k, u, v, e, hn', hp'⟩ := ho
    obtain ⟨j, k1, k2, k3⟩ := p42_key k u v e
    have f0 := p42_ar j n (by omega) hn
    have g1 : 2 * p < 5 * n := by omega
    have g2 : 5 * n < 3 * p := by omega
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (2 : ℝ) * p < 5 * n := by exact_mod_cast g1
    have c2 : (5 : ℝ) * n < 3 * p := by exact_mod_cast g2
    have u1 : (p : ℝ) / n < 5 / 2 := by
      rw [div_lt_iff₀ hpos]
      linarith
    have u2 : 5 / 3 < (p : ℝ) / n := by
      rw [lt_div_iff₀ hpos]
      linarith
    constructor <;> linarith

