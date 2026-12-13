import OMAStatements.S_oeis_a288734

import Mathlib

/-!
# OEIS A288734: the limit p/n -> 2 and the bounds, with equality allowed

Block structure of the words (four families of blocks permuted by the map), a balance invariant along the doubling
recursion, and 2n - p = O(log n).
-/

namespace A288734Corrected
open OMA.S_oeis_a288734

theorem p73_s00 (t : List Bool) :
    scan (false :: false :: t) = true :: false :: false :: false :: scan t := by
  rw [scan]

theorem p73_s10 (t : List Bool) : scan (true :: false :: t) = false :: true :: scan t := by
  rw [scan]

theorem p73_sb1 (b : Bool) (t : List Bool) : scan (b :: true :: t) = b :: scan (true :: t) := by
  cases b <;> rw [scan]

theorem p73_snil : scan [] = [] := rfl

def p73r110 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => true :: true :: false :: p73r110 j t

def p73r101 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => true :: false :: true :: p73r101 j t

def p73r011 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => false :: true :: true :: p73r011 j t

def p73B (j : ℕ) (t : List Bool) : List Bool := false :: p73r110 j (false :: false :: t)

def p73C (j : ℕ) (t : List Bool) : List Bool :=
  false :: true :: p73r011 j (false :: false :: false :: t)

def p73D (j : ℕ) (t : List Bool) : List Bool :=
  false :: false :: p73r110 j (true :: true :: false :: false :: false :: t)

def p73E (j : ℕ) (t : List Bool) : List Bool :=
  true :: false :: false :: false :: true :: false ::
    p73r110 j (true :: true :: false :: false :: false :: t)

theorem p73_sh1 : ∀ (j : ℕ) (s : List Bool), p73r101 j (true :: s) = true :: p73r011 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p73r101, p73r011, ih]

theorem p73_sh2 : ∀ (j : ℕ) (s : List Bool), p73r110 j (true :: s) = true :: p73r101 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p73r110, p73r101, ih]

theorem p73_sh3 : ∀ (j : ℕ) (s : List Bool),
    p73r110 j (true :: true :: false :: s) = true :: true :: false :: p73r110 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p73r110, ih]

theorem p73_LA : ∀ (j : ℕ) (t : List Bool), scan (p73r110 j (false :: false :: t)) =
    p73r101 j (true :: false :: false :: false :: scan t) := by
  intro j
  induction j with
  | zero => intro t; exact p73_s00 t
  | succ j ih => intro t; simp only [p73r110, p73r101, p73_sb1, p73_s10, ih]

theorem p73_LB : ∀ (j : ℕ) (t : List Bool),
    scan (true :: p73r011 j (false :: false :: false :: t)) =
    false :: true :: p73r101 j (true :: false :: false :: false :: scan t) := by
  intro j
  induction j with
  | zero => intro t; simp only [p73r011, p73r101, p73_s10, p73_s00]
  | succ j ih => intro t; simp only [p73r011, p73r101, p73_sb1, p73_s10, ih]

theorem p73_LC : ∀ (j : ℕ) (t : List Bool),
    scan (p73r110 j (true :: true :: false :: false :: false :: t)) =
    true :: false :: p73r110 j (true :: true :: false :: false :: false :: scan t) := by
  intro j
  induction j with
  | zero => intro t; simp only [p73r110, p73_sb1, p73_s10, p73_s00]
  | succ j ih => intro t; simp only [p73r110, p73_sb1, p73_s10, ih]

theorem p73_S1 (j : ℕ) (t : List Bool) : scan (p73B (j + 1) t) = p73C (j + 1) (scan t) := by
  simp only [p73B, p73C, p73r110, p73r011, p73_sb1, p73_s10, p73_LA, p73_sh1]

theorem p73_S2 (j : ℕ) (t : List Bool) : scan (p73C j t) = p73D j (scan t) := by
  simp only [p73C, p73D, p73_sb1, p73_LB, p73_sh2]

theorem p73_S3 (j : ℕ) (t : List Bool) : scan (p73D j t) = p73E j (scan t) := by
  simp only [p73D, p73E, p73_s00, p73_LC]

theorem p73_S4 (j : ℕ) (t : List Bool) :
    scan (p73E j t) = p73B 1 (p73B (j + 2) (scan t)) := by
  simp only [p73E, p73_s10, p73_s00, p73_LC]
  simp only [p73B, p73r110, p73_sh3]

def p73Pg (X : ℕ → List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, t => t
  | k + 1, t => p73Pg X k (X (2 * k + 1) (p73Pg X k t))

theorem p73_Pscan (X Y : ℕ → List Bool → List Bool)
    (h : ∀ (j : ℕ) (t : List Bool), scan (X (j + 1) t) = Y (j + 1) (scan t)) :
    ∀ (k : ℕ) (t : List Bool), scan (p73Pg X k t) = p73Pg Y k (scan t) := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    show scan (p73Pg X k (X (2 * k + 1) (p73Pg X k t))) =
      p73Pg Y k (Y (2 * k + 1) (p73Pg Y k (scan t)))
    rw [ih, h, ih]

def p73F (t : List Bool) : List Bool := scan (scan (scan (scan t)))

theorem p73_FB (j : ℕ) (t : List Bool) :
    p73F (p73B (j + 1) t) = p73B 1 (p73B (j + 3) (p73F t)) := by
  show scan (scan (scan (scan (p73B (j + 1) t)))) =
    p73B 1 (p73B (j + 3) (scan (scan (scan (scan t)))))
  rw [p73_S1, p73_S2, p73_S3]
  exact p73_S4 (j + 1) _

theorem p73_FP : ∀ (k j : ℕ) (t : List Bool),
    p73F (p73Pg p73B k (p73B (j + 1) t)) = p73Pg p73B (k + 1) (p73B (j + 3) (p73F t)) := by
  intro k
  induction k with
  | zero => intro j t; exact p73_FB j t
  | succ k ih =>
    intro j t
    show p73F (p73Pg p73B k (p73B (2 * k + 1) (p73Pg p73B k (p73B (j + 1) t)))) =
      p73Pg p73B (k + 1) (p73B (2 * k + 3) (p73Pg p73B (k + 1) (p73B (j + 3) (p73F t))))
    rw [ih (2 * k), ih j]

theorem p73_wordB : ∀ k : ℕ, word (4 * k + 2) = p73Pg p73B k (p73B (2 * k + 1) []) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show p73F (word (4 * k + 2)) = p73Pg p73B (k + 1) (p73B (2 * k + 3) (p73F []))
    rw [ih, p73_FP k (2 * k) []]

theorem p73_wordC (k : ℕ) : word (4 * k + 3) = p73Pg p73C k (p73C (2 * k + 1) []) := by
  show scan (word (4 * k + 2)) = _
  rw [p73_wordB, p73_Pscan p73B p73C p73_S1, p73_S1, p73_snil]

theorem p73_wordD (k : ℕ) : word (4 * k + 4) = p73Pg p73D k (p73D (2 * k + 1) []) := by
  show scan (word (4 * k + 3)) = _
  rw [p73_wordC, p73_Pscan p73C p73D (fun j t => p73_S2 (j + 1) t), p73_S2, p73_snil]

theorem p73_wordE (k : ℕ) : word (4 * k + 5) = p73Pg p73E k (p73E (2 * k + 1) []) := by
  show scan (word (4 * k + 4)) = _
  rw [p73_wordD, p73_Pscan p73D p73E (fun j t => p73_S3 (j + 1) t), p73_S3, p73_snil]

def p73G : ℤ → ℤ → ℤ → List Bool → Prop
  | _, _, _, [] => True
  | a, lo, hi, false :: w => lo ≤ a ∧ a ≤ hi ∧ p73G (a + 1) lo hi w
  | a, lo, hi, true :: w => p73G (a - 1) lo hi w

theorem p73_Gf (a lo hi : ℤ) (w : List Bool) :
    p73G a lo hi (false :: w) = (lo ≤ a ∧ a ≤ hi ∧ p73G (a + 1) lo hi w) := rfl

theorem p73_Gt (a lo hi : ℤ) (w : List Bool) :
    p73G a lo hi (true :: w) = p73G (a - 1) lo hi w := rfl

theorem p73_Geq {a b lo hi : ℤ} {w : List Bool} (h : p73G a lo hi w) (e : a = b) :
    p73G b lo hi w := e ▸ h

theorem p73_G110 : ∀ (j : ℕ) (b lo hi : ℤ) (t : List Bool), lo ≤ b - 1 - j → b - 2 ≤ hi →
    p73G (b - j) lo hi t → p73G b lo hi (p73r110 j t) := by
  intro j
  induction j with
  | zero => intro b lo hi t _ _ h; exact p73_Geq h (by simp)
  | succ j ih =>
    intro b lo hi t h1 h2 h3
    show p73G b lo hi (true :: true :: false :: p73r110 j t)
    rw [p73_Gt, p73_Gt, p73_Gf]
    refine ⟨by push_cast at h1; omega, by omega, ?_⟩
    apply ih _ lo hi t (by push_cast at h1; omega) (by omega)
    exact p73_Geq h3 (by push_cast; ring)

theorem p73_G011 : ∀ (j : ℕ) (b lo hi : ℤ) (t : List Bool), lo ≤ b - j → b ≤ hi →
    p73G (b - j) lo hi t → p73G b lo hi (p73r011 j t) := by
  intro j
  induction j with
  | zero => intro b lo hi t _ _ h; exact p73_Geq h (by simp)
  | succ j ih =>
    intro b lo hi t h1 h2 h3
    show p73G b lo hi (false :: true :: true :: p73r011 j t)
    rw [p73_Gf, p73_Gt, p73_Gt]
    refine ⟨by push_cast at h1; omega, h2, ?_⟩
    apply ih _ lo hi t (by push_cast at h1; omega) (by omega)
    exact p73_Geq h3 (by push_cast; ring)

def p73Good (X : ℕ → List Bool → List Bool) : Prop :=
  ∀ (j : ℕ) (a lo hi : ℤ) (t : List Bool), lo ≤ a - ((j : ℤ) + 1) → a + 1 ≤ hi →
    p73G (a + 2 - j) lo hi t → p73G a lo hi (X (j + 1) t)

theorem p73_goodB : p73Good p73B := by
  intro j a lo hi t h1 h2 h3
  show p73G a lo hi (false :: p73r110 (j + 1) (false :: false :: t))
  rw [p73_Gf]
  refine ⟨by omega, by omega, ?_⟩
  apply p73_G110 (j + 1) (a + 1) lo hi _ (by push_cast; omega) (by omega)
  rw [p73_Gf, p73_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega, ?_⟩
  exact p73_Geq h3 (by push_cast; ring)

theorem p73_goodC : p73Good p73C := by
  intro j a lo hi t h1 h2 h3
  show p73G a lo hi (false :: true :: p73r011 (j + 1) (false :: false :: false :: t))
  rw [p73_Gf, p73_Gt]
  refine ⟨by omega, by omega, ?_⟩
  apply p73_G011 (j + 1) (a + 1 - 1) lo hi _ (by push_cast; omega) (by omega)
  rw [p73_Gf, p73_Gf, p73_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, ?_⟩
  exact p73_Geq h3 (by push_cast; ring)

theorem p73_goodE : p73Good p73E := by
  intro j a lo hi t h1 h2 h3
  show p73G a lo hi (true :: false :: false :: false :: true :: false ::
    p73r110 (j + 1) (true :: true :: false :: false :: false :: t))
  rw [p73_Gt, p73_Gf, p73_Gf, p73_Gf, p73_Gt, p73_Gf]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  apply p73_G110 (j + 1) _ lo hi _ (by push_cast; omega) (by omega)
  rw [p73_Gt, p73_Gt, p73_Gf, p73_Gf, p73_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, ?_⟩
  exact p73_Geq h3 (by push_cast; ring)

theorem p73_GP (X : ℕ → List Bool → List Bool) (hX : p73Good X) :
    ∀ (k : ℕ) (a lo hi : ℤ) (t : List Bool), lo ≤ a - 1 → a + 2 * (k : ℤ) + 1 ≤ hi →
    p73G (a + 2 * k) lo hi t → p73G a lo hi (p73Pg X k t) := by
  intro k
  induction k with
  | zero => intro a lo hi t _ _ h; exact p73_Geq h (by simp)
  | succ k ih =>
    intro a lo hi t h1 h2 h3
    push_cast at h2
    show p73G a lo hi (p73Pg X k (X (2 * k + 1) (p73Pg X k t)))
    apply ih a lo hi _ h1 (by omega)
    apply hX (2 * k) (a + 2 * k) lo hi _ (by push_cast; omega) (by omega)
    apply ih _ lo hi t (by push_cast; omega) (by push_cast; omega)
    exact p73_Geq h3 (by push_cast; ring)

theorem p73_GW (X : ℕ → List Bool → List Bool) (hX : p73Good X) (k : ℕ) :
    p73G 0 (-1) (2 * (k : ℤ) + 1) (p73Pg X k (X (2 * k + 1) [])) := by
  apply p73_GP X hX k 0 (-1) _ _ (by omega) (by omega)
  apply hX (2 * k) _ (-1) _ [] (by push_cast; omega) (by omega)
  exact True.intro

theorem p73_Gex : ∀ (u v : List Bool) (a lo hi : ℤ), p73G a lo hi (u ++ false :: v) →
    lo ≤ a + 2 * (u.count false : ℤ) - u.length ∧
      a + 2 * (u.count false : ℤ) - u.length ≤ hi := by
  intro u
  induction u with
  | nil =>
    intro v a lo hi h
    rw [List.nil_append, p73_Gf] at h
    simp only [List.count_nil, List.length_nil, Nat.cast_zero]
    constructor <;> omega
  | cons b u ih =>
    intro v a lo hi h
    cases b with
    | true =>
      rw [List.cons_append, p73_Gt] at h
      have h2 := ih v (a - 1) lo hi h
      rw [List.count_cons_of_ne (by decide), List.length_cons]
      push_cast
      constructor <;> omega
    | false =>
      rw [List.cons_append, p73_Gf] at h
      have h2 := ih v (a + 1) lo hi h.2.2
      rw [List.count_cons_self, List.length_cons]
      push_cast
      constructor <;> omega

theorem p73_rapp110 : ∀ (j : ℕ) (t : List Bool), p73r110 j t = p73r110 j [] ++ t := by
  intro j
  induction j with
  | zero => intro t; rfl
  | succ j ih =>
    intro t
    show true :: true :: false :: p73r110 j t = true :: true :: false :: (p73r110 j [] ++ t)
    rw [ih t]

theorem p73_rapp011 : ∀ (j : ℕ) (t : List Bool), p73r011 j t = p73r011 j [] ++ t := by
  intro j
  induction j with
  | zero => intro t; rfl
  | succ j ih =>
    intro t
    show false :: true :: true :: p73r011 j t = false :: true :: true :: (p73r011 j [] ++ t)
    rw [ih t]

theorem p73_appB (j : ℕ) (t : List Bool) : p73B j t = p73B j [] ++ t := by
  unfold p73B
  rw [p73_rapp110 j (false :: false :: t), p73_rapp110 j [false, false]]
  simp

theorem p73_appC (j : ℕ) (t : List Bool) : p73C j t = p73C j [] ++ t := by
  unfold p73C
  rw [p73_rapp011 j (false :: false :: false :: t), p73_rapp011 j [false, false, false]]
  simp

theorem p73_appE (j : ℕ) (t : List Bool) : p73E j t = p73E j [] ++ t := by
  unfold p73E
  rw [p73_rapp110 j (true :: true :: false :: false :: false :: t),
    p73_rapp110 j [true, true, false, false, false]]
  simp

theorem p73_c110 : ∀ (j : ℕ) (t : List Bool),
    (p73r110 j t).count false = j + t.count false := by
  intro j
  induction j with
  | zero => intro t; simp [p73r110]
  | succ j ih =>
    intro t
    show (true :: true :: false :: p73r110 j t).count false = j + 1 + t.count false
    rw [List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide),
      List.count_cons_self, ih]
    omega

theorem p73_c011 : ∀ (j : ℕ) (t : List Bool),
    (p73r011 j t).count false = j + t.count false := by
  intro j
  induction j with
  | zero => intro t; simp [p73r011]
  | succ j ih =>
    intro t
    show (false :: true :: true :: p73r011 j t).count false = j + 1 + t.count false
    rw [List.count_cons_self, List.count_cons_of_ne (by decide),
      List.count_cons_of_ne (by decide), ih]
    omega

theorem p73_cntB (j : ℕ) (t : List Bool) : (p73B j t).count false = j + 3 + t.count false := by
  unfold p73B
  simp only [List.count_cons_self, p73_c110]
  omega

theorem p73_cntC (j : ℕ) (t : List Bool) : (p73C j t).count false = j + 4 + t.count false := by
  unfold p73C
  simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide), p73_c011]
  omega

theorem p73_cntE (j : ℕ) (t : List Bool) : (p73E j t).count false = j + 7 + t.count false := by
  unfold p73E
  simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide), p73_c110]
  omega

theorem p73_Papp (X : ℕ → List Bool → List Bool)
    (hA : ∀ (j : ℕ) (t : List Bool), X j t = X j [] ++ t) :
    ∀ (k : ℕ) (t : List Bool), p73Pg X k t = p73Pg X k [] ++ t := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    show p73Pg X k (X (2 * k + 1) (p73Pg X k t)) =
      p73Pg X k (X (2 * k + 1) (p73Pg X k [])) ++ t
    rw [ih (X (2 * k + 1) (p73Pg X k t)), ih (X (2 * k + 1) (p73Pg X k [])),
      hA (2 * k + 1) (p73Pg X k t), hA (2 * k + 1) (p73Pg X k []), ih t]
    simp

theorem p73_chain (X : ℕ → List Bool → List Bool)
    (hA : ∀ (j : ℕ) (t : List Bool), X j t = X j [] ++ t) (k : ℕ) :
    p73Pg X (k + 1) (X (2 * (k + 1) + 1) []) =
      p73Pg X k (X (2 * k + 1) []) ++ p73Pg X k (X (2 * k + 3) []) := by
  show p73Pg X k (X (2 * k + 1) (p73Pg X k (X (2 * k + 3) []))) = _
  rw [p73_Papp X hA k (X (2 * k + 1) (p73Pg X k (X (2 * k + 3) []))),
    hA (2 * k + 1) (p73Pg X k (X (2 * k + 3) [])), p73_Papp X hA k (X (2 * k + 1) [])]
  simp

theorem p73_Pcnt (X : ℕ → List Bool → List Bool) (c : ℕ)
    (hc : ∀ (j : ℕ) (t : List Bool), (X j t).count false = j + c + t.count false) :
    ∀ (k : ℕ) (t : List Bool),
      (p73Pg X k t).count false + 2 * k + c + 3 = (c + 3) * 2 ^ k + t.count false := by
  intro k
  induction k with
  | zero => intro t; simp [p73Pg]; omega
  | succ k ih =>
    intro t
    show (p73Pg X k (X (2 * k + 1) (p73Pg X k t))).count false + 2 * (k + 1) + c + 3 =
      (c + 3) * 2 ^ (k + 1) + t.count false
    have h1 := ih (X (2 * k + 1) (p73Pg X k t))
    have h2 := ih t
    rw [hc] at h1
    have e : (c + 3) * 2 ^ (k + 1) = 2 * ((c + 3) * 2 ^ k) := by ring
    rw [e]
    omega

theorem p73_key (X : ℕ → List Bool → List Bool) (hX : p73Good X)
    (hA : ∀ (j : ℕ) (t : List Bool), X j t = X j [] ++ t) (c : ℕ)
    (hc : ∀ (j : ℕ) (t : List Bool), (X j t).count false = j + c + t.count false) :
    ∀ (k : ℕ) (u v : List Bool), p73Pg X k (X (2 * k + 1) []) = u ++ false :: v →
    ∃ j : ℕ, 2 ^ j ≤ u.count false + 2 ∧ u.length ≤ 2 * u.count false + 1 ∧
      2 * u.count false ≤ u.length + 2 * j + 3 := by
  have bnd : ∀ (k : ℕ) (u v : List Bool), p73Pg X k (X (2 * k + 1) []) = u ++ false :: v →
      u.length ≤ 2 * u.count false + 1 ∧ 2 * u.count false ≤ u.length + 2 * k + 1 := by
    intro k u v e
    have h := p73_GW X hX k
    rw [e] at h
    have h2 := p73_Gex u v 0 _ _ h
    constructor <;> omega
  intro k
  induction k with
  | zero =>
    intro u v e
    have h := bnd 0 u v e
    exact ⟨0, by rw [pow_zero]; omega, h.1, by omega⟩
  | succ k ih =>
    intro u v e
    have hb := bnd (k + 1) u v e
    have hc0 := p73_Pcnt X c hc k (X (2 * k + 1) [])
    rw [hc, List.count_nil] at hc0
    have hm : 2 ^ k ≤ (c + 3) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    rw [p73_chain X hA k] at e
    have big : (p73Pg X k (X (2 * k + 1) [])).count false ≤ u.count false →
        ∃ j : ℕ, 2 ^ j ≤ u.count false + 2 ∧ u.length ≤ 2 * u.count false + 1 ∧
          2 * u.count false ≤ u.length + 2 * j + 3 := fun hh => ⟨k, by omega, hb.1, by omega⟩
    rcases List.append_eq_append_iff.mp e with ⟨a', hu, _⟩ | ⟨c', hw, hv⟩
    · apply big
      rw [hu, List.count_append]
      omega
    · cases c' with
      | nil =>
        apply big
        rw [List.append_nil] at hw
        rw [hw]
      | cons d cs =>
        rw [List.cons_append] at hv
        injection hv with q1 q2
        subst q1
        exact ih u cs hw

theorem p73_pow : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem p73_sq : ∀ j : ℕ, (j + 3) * (j + 3) ≤ 9 * 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; nlinarith [ih, Nat.zero_le (j * j)]

theorem p73_lim (n p j : ℕ) (h1 : 2 ^ j ≤ n + 1) (h2 : p ≤ 2 * n) (h3 : 2 * n ≤ p + 2 * j + 4)
    (hn1 : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 72 / (ε * ε) < N) (hn : N ≤ n) :
    |(p:ℝ)/n - 2| < ε := by
  have f4 : (j + 3) * (j + 3) ≤ 9 * (n + 1) := le_trans (p73_sq j) (by omega)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c2 : (p : ℝ) ≤ 2 * n := by exact_mod_cast h2
  have c3 : (2 : ℝ) * n ≤ p + 2 * j + 4 := by exact_mod_cast h3
  have c4 : ((j : ℝ) + 3) * ((j : ℝ) + 3) ≤ 9 * ((n : ℝ) + 1) := by exact_mod_cast f4
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have he : (0 : ℝ) < ε * ε := by positivity
  rw [div_lt_iff₀ he] at hN
  have h72 : 72 < (n : ℝ) * (ε * ε) :=
    lt_of_lt_of_le hN (mul_le_mul_of_nonneg_right hNn he.le)
  have h72n := mul_lt_mul_of_pos_right h72 hpos
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hJ : 2 * ((j : ℝ) + 3) < ε * n := by
    by_contra hh
    have hh' : ε * (n : ℝ) ≤ 2 * ((j : ℝ) + 3) := not_lt.mp hh
    have hsq := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ ε * n) hh'
    nlinarith [hsq, c4, h72n, hn1']
  rw [abs_lt]
  constructor
  · have h := (lt_div_iff₀ hpos).mpr
      (by nlinarith [hJ, c3, hj0] : (2 - ε) * (n : ℝ) < (p : ℝ))
    linarith
  · have h := (div_le_iff₀ hpos).mpr (by linarith : (p : ℝ) ≤ 2 * (n : ℝ))
    linarith

theorem p73_eq_a288734 : occurrence 6 12 ∧ ¬ (0 < 2 - ((12 : ℕ) : ℝ) / (6 : ℕ)) := by
  refine ⟨⟨1, [true, false, false, false, true, false, true, true, false, true, true], [false, false], by decide, rfl, rfl⟩, ?_⟩
  norm_num
theorem p73_pre (k : ℕ) : ∃ s : List Bool, word (4 * k + 5) = word (4 * k + 1) ++ s := by
  rcases k with _ | m
  · exact ⟨[true, false, true, true, false, true, true, false, false, false], rfl⟩
  · refine ⟨p73Pg p73E m (p73E (2 * m + 3) []), ?_⟩
    have h : 4 * (m + 1) + 1 = 4 * m + 5 := by ring
    rw [h, p73_wordE m, p73_wordE (m + 1)]
    exact p73_chain p73E p73_appE m

theorem p73_head : ∀ k : ℕ, ∃ s : List Bool, word (4 * k + 1) = true :: s := by
  intro k
  induction k with
  | zero => exact ⟨[false, false, false], rfl⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := p73_pre k
    have h : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
    rw [h, hs', hs]
    exact ⟨s ++ s', rfl⟩

theorem p73_keyW (k : ℕ) (u v : List Bool) (e : word (4 * k + 1) = u ++ false :: v) :
    ∃ j : ℕ, 2 ^ j ≤ u.count false + 2 ∧ u.length ≤ 2 * u.count false + 1 ∧
      2 * u.count false ≤ u.length + 2 * j + 3 := by
  obtain ⟨s, hs⟩ := p73_pre k
  rw [e, p73_wordE] at hs
  apply p73_key p73E p73_goodE p73_appE 7 p73_cntE k u (v ++ s)
  rw [hs]
  simp

theorem p73_lt (k : ℕ) (u v : List Bool) (e : word (4 * k + 1) = u ++ false :: v) :
    u.count false < u.length := by
  obtain ⟨s, hs⟩ := p73_head k
  rw [hs] at e
  cases u with
  | nil => simp at e
  | cons b u =>
    rw [List.cons_append] at e
    injection e with q1 q2
    subst q1
    rw [List.count_cons_of_ne (by decide), List.length_cons]
    have := List.count_le_length (a := false) (l := u)
    omega

end A288734Corrected

open OMA.S_oeis_a288734 A288734Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a288734.main := by
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (72 / (ε * ε))
    refine ⟨N + 1, fun n p hn ho => ?_⟩
    obtain ⟨k, u, v, e, hn', hp'⟩ := ho
    obtain ⟨j, k1, k2, k3⟩ := p73_keyW k u v e
    exact p73_lim n p j (by omega) (by omega) (by omega) (by omega) ε hε N hN (by omega)
  · intro n p ho
    obtain ⟨k, u, v, e, hn', hp'⟩ := ho
    obtain ⟨j, k1, k2, k3⟩ := p73_keyW k u v e
    have hl := p73_lt k u v e
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (p : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : p ≤ 2 * n)
    have c2 : (n : ℝ) < p := by exact_mod_cast (by omega : n < p)
    have u1 : (p : ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    have u2 : 1 < (p : ℝ) / n := by
      rw [lt_div_iff₀ hpos]
      linarith
    constructor <;> linarith

