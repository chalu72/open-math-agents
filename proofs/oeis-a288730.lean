import OMAStatements.S_oeis_a288730

import Mathlib

/-!
# OEIS A288730: a(n)/n → 2 and 0 ≤ 2 - a(n)/n ≤ 1

Four passes map the block B_j = 00 (110)^j 00 to B_2 B_{j+2}; the iterates 4k+4 are concatenations of such blocks with a
2-adic pattern. A running balance of zeros and ones gives n ≤ a(n) ≤ 2n ≤ a(n) + 2j + 4 with 2^j ≤ n + 1.
-/

namespace A288730Corrected
open OMA.S_oeis_a288730 Filter Topology

theorem p99_s00 (t : List Bool) :
    step (false :: false :: t) = true :: false :: false :: false :: step t := by
  rw [step]

theorem p99_s10 (t : List Bool) : step (true :: false :: t) = false :: true :: step t := by
  rw [step]

theorem p99_sb1 (b : Bool) (t : List Bool) : step (b :: true :: t) = b :: step (true :: t) := by
  cases b <;> simp [step]

theorem p99_snil : step [] = [] := by
  simp [step]

def p99r110 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => true :: true :: false :: p99r110 j t

def p99r101 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => true :: false :: true :: p99r101 j t

def p99r011 : ℕ → List Bool → List Bool
  | 0, t => t
  | j + 1, t => false :: true :: true :: p99r011 j t

def p99B (j : ℕ) (t : List Bool) : List Bool := false :: p99r110 j (false :: false :: t)

def p99C (j : ℕ) (t : List Bool) : List Bool :=
  false :: true :: p99r011 j (false :: false :: false :: t)

def p99D (j : ℕ) (t : List Bool) : List Bool :=
  false :: false :: p99r110 j (true :: true :: false :: false :: false :: t)

def p99E (j : ℕ) (t : List Bool) : List Bool :=
  true :: false :: false :: false :: true :: false ::
    p99r110 j (true :: true :: false :: false :: false :: t)

theorem p99_sh1 : ∀ (j : ℕ) (s : List Bool), p99r101 j (true :: s) = true :: p99r011 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p99r101, p99r011, ih]

theorem p99_sh2 : ∀ (j : ℕ) (s : List Bool), p99r110 j (true :: s) = true :: p99r101 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p99r110, p99r101, ih]

theorem p99_sh3 : ∀ (j : ℕ) (s : List Bool),
    p99r110 j (true :: true :: false :: s) = true :: true :: false :: p99r110 j s := by
  intro j
  induction j with
  | zero => intro s; rfl
  | succ j ih => intro s; simp only [p99r110, ih]

theorem p99_LA : ∀ (j : ℕ) (t : List Bool), step (p99r110 j (false :: false :: t)) =
    p99r101 j (true :: false :: false :: false :: step t) := by
  intro j
  induction j with
  | zero => intro t; exact p99_s00 t
  | succ j ih => intro t; simp only [p99r110, p99r101, p99_sb1, p99_s10, ih]

theorem p99_LB : ∀ (j : ℕ) (t : List Bool),
    step (true :: p99r011 j (false :: false :: false :: t)) =
    false :: true :: p99r101 j (true :: false :: false :: false :: step t) := by
  intro j
  induction j with
  | zero => intro t; simp only [p99r011, p99r101, p99_s10, p99_s00]
  | succ j ih => intro t; simp only [p99r011, p99r101, p99_sb1, p99_s10, ih]

theorem p99_LC : ∀ (j : ℕ) (t : List Bool),
    step (p99r110 j (true :: true :: false :: false :: false :: t)) =
    true :: false :: p99r110 j (true :: true :: false :: false :: false :: step t) := by
  intro j
  induction j with
  | zero => intro t; simp only [p99r110, p99_sb1, p99_s10, p99_s00]
  | succ j ih => intro t; simp only [p99r110, p99_sb1, p99_s10, ih]

theorem p99_S1 (j : ℕ) (t : List Bool) : step (p99B (j + 1) t) = p99C (j + 1) (step t) := by
  simp only [p99B, p99C, p99r110, p99r011, p99_sb1, p99_s10, p99_LA, p99_sh1]

theorem p99_S2 (j : ℕ) (t : List Bool) : step (p99C j t) = p99D j (step t) := by
  simp only [p99C, p99D, p99_sb1, p99_LB, p99_sh2]

theorem p99_S3 (j : ℕ) (t : List Bool) : step (p99D j t) = p99E j (step t) := by
  simp only [p99D, p99E, p99_s00, p99_LC]

theorem p99_S4 (j : ℕ) (t : List Bool) :
    step (p99E j t) = p99B 1 (p99B (j + 2) (step t)) := by
  simp only [p99E, p99_s10, p99_s00, p99_LC]
  simp only [p99B, p99r110, p99_sh3]

def p99Pg (X : ℕ → List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, t => t
  | k + 1, t => p99Pg X k (X (2 * k + 1) (p99Pg X k t))

theorem p99_Pscan (X Y : ℕ → List Bool → List Bool)
    (h : ∀ (j : ℕ) (t : List Bool), step (X (j + 1) t) = Y (j + 1) (step t)) :
    ∀ (k : ℕ) (t : List Bool), step (p99Pg X k t) = p99Pg Y k (step t) := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    show step (p99Pg X k (X (2 * k + 1) (p99Pg X k t))) =
      p99Pg Y k (Y (2 * k + 1) (p99Pg Y k (step t)))
    rw [ih, h, ih]

def p99F (t : List Bool) : List Bool := step (step (step (step t)))

theorem p99_FB (j : ℕ) (t : List Bool) :
    p99F (p99B (j + 1) t) = p99B 1 (p99B (j + 3) (p99F t)) := by
  show step (step (step (step (p99B (j + 1) t)))) =
    p99B 1 (p99B (j + 3) (step (step (step (step t)))))
  rw [p99_S1, p99_S2, p99_S3]
  exact p99_S4 (j + 1) _

theorem p99_FP : ∀ (k j : ℕ) (t : List Bool),
    p99F (p99Pg p99B k (p99B (j + 1) t)) = p99Pg p99B (k + 1) (p99B (j + 3) (p99F t)) := by
  intro k
  induction k with
  | zero => intro j t; exact p99_FB j t
  | succ k ih =>
    intro j t
    show p99F (p99Pg p99B k (p99B (2 * k + 1) (p99Pg p99B k (p99B (j + 1) t)))) =
      p99Pg p99B (k + 1) (p99B (2 * k + 3) (p99Pg p99B (k + 1) (p99B (j + 3) (p99F t))))
    rw [ih (2 * k), ih j]

theorem p99_wordB : ∀ k : ℕ, word (4 * k + 2) = p99Pg p99B k (p99B (2 * k + 1) []) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show p99F (word (4 * k + 2)) = p99Pg p99B (k + 1) (p99B (2 * k + 3) (p99F []))
    rw [ih, p99_FP k (2 * k) []]

theorem p99_wordC (k : ℕ) : word (4 * k + 3) = p99Pg p99C k (p99C (2 * k + 1) []) := by
  show step (word (4 * k + 2)) = _
  rw [p99_wordB, p99_Pscan p99B p99C p99_S1, p99_S1, p99_snil]

theorem p99_wordD (k : ℕ) : word (4 * k + 4) = p99Pg p99D k (p99D (2 * k + 1) []) := by
  show step (word (4 * k + 3)) = _
  rw [p99_wordC, p99_Pscan p99C p99D (fun j t => p99_S2 (j + 1) t), p99_S2, p99_snil]

theorem p99_wordE (k : ℕ) : word (4 * k + 5) = p99Pg p99E k (p99E (2 * k + 1) []) := by
  show step (word (4 * k + 4)) = _
  rw [p99_wordD, p99_Pscan p99D p99E (fun j t => p99_S3 (j + 1) t), p99_S3, p99_snil]

def p99G : ℤ → ℤ → ℤ → List Bool → Prop
  | _, _, _, [] => True
  | a, lo, hi, false :: w => lo ≤ a ∧ a ≤ hi ∧ p99G (a + 1) lo hi w
  | a, lo, hi, true :: w => p99G (a - 1) lo hi w

theorem p99_Gf (a lo hi : ℤ) (w : List Bool) :
    p99G a lo hi (false :: w) = (lo ≤ a ∧ a ≤ hi ∧ p99G (a + 1) lo hi w) := rfl

theorem p99_Gt (a lo hi : ℤ) (w : List Bool) :
    p99G a lo hi (true :: w) = p99G (a - 1) lo hi w := rfl

theorem p99_Geq {a b lo hi : ℤ} {w : List Bool} (h : p99G a lo hi w) (e : a = b) :
    p99G b lo hi w := e ▸ h

theorem p99_G110 : ∀ (j : ℕ) (b lo hi : ℤ) (t : List Bool), lo ≤ b - 1 - j → b - 2 ≤ hi →
    p99G (b - j) lo hi t → p99G b lo hi (p99r110 j t) := by
  intro j
  induction j with
  | zero => intro b lo hi t _ _ h; exact p99_Geq h (by simp)
  | succ j ih =>
    intro b lo hi t h1 h2 h3
    show p99G b lo hi (true :: true :: false :: p99r110 j t)
    rw [p99_Gt, p99_Gt, p99_Gf]
    refine ⟨by push_cast at h1; omega, by omega, ?_⟩
    apply ih _ lo hi t (by push_cast at h1; omega) (by omega)
    exact p99_Geq h3 (by push_cast; ring)

theorem p99_G011 : ∀ (j : ℕ) (b lo hi : ℤ) (t : List Bool), lo ≤ b - j → b ≤ hi →
    p99G (b - j) lo hi t → p99G b lo hi (p99r011 j t) := by
  intro j
  induction j with
  | zero => intro b lo hi t _ _ h; exact p99_Geq h (by simp)
  | succ j ih =>
    intro b lo hi t h1 h2 h3
    show p99G b lo hi (false :: true :: true :: p99r011 j t)
    rw [p99_Gf, p99_Gt, p99_Gt]
    refine ⟨by push_cast at h1; omega, h2, ?_⟩
    apply ih _ lo hi t (by push_cast at h1; omega) (by omega)
    exact p99_Geq h3 (by push_cast; ring)

def p99Good (X : ℕ → List Bool → List Bool) : Prop :=
  ∀ (j : ℕ) (a lo hi : ℤ) (t : List Bool), lo ≤ a - ((j : ℤ) + 1) → a + 1 ≤ hi →
    p99G (a + 2 - j) lo hi t → p99G a lo hi (X (j + 1) t)

theorem p99_goodB : p99Good p99B := by
  intro j a lo hi t h1 h2 h3
  show p99G a lo hi (false :: p99r110 (j + 1) (false :: false :: t))
  rw [p99_Gf]
  refine ⟨by omega, by omega, ?_⟩
  apply p99_G110 (j + 1) (a + 1) lo hi _ (by push_cast; omega) (by omega)
  rw [p99_Gf, p99_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega, ?_⟩
  exact p99_Geq h3 (by push_cast; ring)

theorem p99_goodC : p99Good p99C := by
  intro j a lo hi t h1 h2 h3
  show p99G a lo hi (false :: true :: p99r011 (j + 1) (false :: false :: false :: t))
  rw [p99_Gf, p99_Gt]
  refine ⟨by omega, by omega, ?_⟩
  apply p99_G011 (j + 1) (a + 1 - 1) lo hi _ (by push_cast; omega) (by omega)
  rw [p99_Gf, p99_Gf, p99_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, ?_⟩
  exact p99_Geq h3 (by push_cast; ring)

theorem p99_goodE : p99Good p99E := by
  intro j a lo hi t h1 h2 h3
  show p99G a lo hi (true :: false :: false :: false :: true :: false ::
    p99r110 (j + 1) (true :: true :: false :: false :: false :: t))
  rw [p99_Gt, p99_Gf, p99_Gf, p99_Gf, p99_Gt, p99_Gf]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  apply p99_G110 (j + 1) _ lo hi _ (by push_cast; omega) (by omega)
  rw [p99_Gt, p99_Gt, p99_Gf, p99_Gf, p99_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, ?_⟩
  exact p99_Geq h3 (by push_cast; ring)

theorem p99_GP (X : ℕ → List Bool → List Bool) (hX : p99Good X) :
    ∀ (k : ℕ) (a lo hi : ℤ) (t : List Bool), lo ≤ a - 1 → a + 2 * (k : ℤ) + 1 ≤ hi →
    p99G (a + 2 * k) lo hi t → p99G a lo hi (p99Pg X k t) := by
  intro k
  induction k with
  | zero => intro a lo hi t _ _ h; exact p99_Geq h (by simp)
  | succ k ih =>
    intro a lo hi t h1 h2 h3
    push_cast at h2
    show p99G a lo hi (p99Pg X k (X (2 * k + 1) (p99Pg X k t)))
    apply ih a lo hi _ h1 (by omega)
    apply hX (2 * k) (a + 2 * k) lo hi _ (by push_cast; omega) (by omega)
    apply ih _ lo hi t (by push_cast; omega) (by push_cast; omega)
    exact p99_Geq h3 (by push_cast; ring)

theorem p99_GW (X : ℕ → List Bool → List Bool) (hX : p99Good X) (k : ℕ) :
    p99G 0 (-1) (2 * (k : ℤ) + 1) (p99Pg X k (X (2 * k + 1) [])) := by
  apply p99_GP X hX k 0 (-1) _ _ (by omega) (by omega)
  apply hX (2 * k) _ (-1) _ [] (by push_cast; omega) (by omega)
  exact True.intro

theorem p99_Gex : ∀ (u v : List Bool) (a lo hi : ℤ), p99G a lo hi (u ++ false :: v) →
    lo ≤ a + 2 * (u.count false : ℤ) - u.length ∧
      a + 2 * (u.count false : ℤ) - u.length ≤ hi := by
  intro u
  induction u with
  | nil =>
    intro v a lo hi h
    rw [List.nil_append, p99_Gf] at h
    simp only [List.count_nil, List.length_nil, Nat.cast_zero]
    constructor <;> omega
  | cons b u ih =>
    intro v a lo hi h
    cases b with
    | true =>
      rw [List.cons_append, p99_Gt] at h
      have h2 := ih v (a - 1) lo hi h
      rw [List.count_cons_of_ne (by decide), List.length_cons]
      push_cast
      constructor <;> omega
    | false =>
      rw [List.cons_append, p99_Gf] at h
      have h2 := ih v (a + 1) lo hi h.2.2
      rw [List.count_cons_self, List.length_cons]
      push_cast
      constructor <;> omega

theorem p99_rapp110 : ∀ (j : ℕ) (t : List Bool), p99r110 j t = p99r110 j [] ++ t := by
  intro j
  induction j with
  | zero => intro t; rfl
  | succ j ih =>
    intro t
    show true :: true :: false :: p99r110 j t = true :: true :: false :: (p99r110 j [] ++ t)
    rw [ih t]

theorem p99_rapp011 : ∀ (j : ℕ) (t : List Bool), p99r011 j t = p99r011 j [] ++ t := by
  intro j
  induction j with
  | zero => intro t; rfl
  | succ j ih =>
    intro t
    show false :: true :: true :: p99r011 j t = false :: true :: true :: (p99r011 j [] ++ t)
    rw [ih t]

theorem p99_appB (j : ℕ) (t : List Bool) : p99B j t = p99B j [] ++ t := by
  unfold p99B
  rw [p99_rapp110 j (false :: false :: t), p99_rapp110 j [false, false]]
  simp

theorem p99_appC (j : ℕ) (t : List Bool) : p99C j t = p99C j [] ++ t := by
  unfold p99C
  rw [p99_rapp011 j (false :: false :: false :: t), p99_rapp011 j [false, false, false]]
  simp

theorem p99_appE (j : ℕ) (t : List Bool) : p99E j t = p99E j [] ++ t := by
  unfold p99E
  rw [p99_rapp110 j (true :: true :: false :: false :: false :: t),
    p99_rapp110 j [true, true, false, false, false]]
  simp

theorem p99_c110 : ∀ (j : ℕ) (t : List Bool),
    (p99r110 j t).count false = j + t.count false := by
  intro j
  induction j with
  | zero => intro t; simp [p99r110]
  | succ j ih =>
    intro t
    show (true :: true :: false :: p99r110 j t).count false = j + 1 + t.count false
    rw [List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide),
      List.count_cons_self, ih]
    omega

theorem p99_c011 : ∀ (j : ℕ) (t : List Bool),
    (p99r011 j t).count false = j + t.count false := by
  intro j
  induction j with
  | zero => intro t; simp [p99r011]
  | succ j ih =>
    intro t
    show (false :: true :: true :: p99r011 j t).count false = j + 1 + t.count false
    rw [List.count_cons_self, List.count_cons_of_ne (by decide),
      List.count_cons_of_ne (by decide), ih]
    omega

theorem p99_cntB (j : ℕ) (t : List Bool) : (p99B j t).count false = j + 3 + t.count false := by
  unfold p99B
  simp only [List.count_cons_self, p99_c110]
  omega

theorem p99_cntC (j : ℕ) (t : List Bool) : (p99C j t).count false = j + 4 + t.count false := by
  unfold p99C
  simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide), p99_c011]
  omega

theorem p99_cntE (j : ℕ) (t : List Bool) : (p99E j t).count false = j + 7 + t.count false := by
  unfold p99E
  simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide), p99_c110]
  omega

theorem p99_Papp (X : ℕ → List Bool → List Bool)
    (hA : ∀ (j : ℕ) (t : List Bool), X j t = X j [] ++ t) :
    ∀ (k : ℕ) (t : List Bool), p99Pg X k t = p99Pg X k [] ++ t := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    show p99Pg X k (X (2 * k + 1) (p99Pg X k t)) =
      p99Pg X k (X (2 * k + 1) (p99Pg X k [])) ++ t
    rw [ih (X (2 * k + 1) (p99Pg X k t)), ih (X (2 * k + 1) (p99Pg X k [])),
      hA (2 * k + 1) (p99Pg X k t), hA (2 * k + 1) (p99Pg X k []), ih t]
    simp

theorem p99_chain (X : ℕ → List Bool → List Bool)
    (hA : ∀ (j : ℕ) (t : List Bool), X j t = X j [] ++ t) (k : ℕ) :
    p99Pg X (k + 1) (X (2 * (k + 1) + 1) []) =
      p99Pg X k (X (2 * k + 1) []) ++ p99Pg X k (X (2 * k + 3) []) := by
  show p99Pg X k (X (2 * k + 1) (p99Pg X k (X (2 * k + 3) []))) = _
  rw [p99_Papp X hA k (X (2 * k + 1) (p99Pg X k (X (2 * k + 3) []))),
    hA (2 * k + 1) (p99Pg X k (X (2 * k + 3) [])), p99_Papp X hA k (X (2 * k + 1) [])]
  simp

theorem p99_Pcnt (X : ℕ → List Bool → List Bool) (c : ℕ)
    (hc : ∀ (j : ℕ) (t : List Bool), (X j t).count false = j + c + t.count false) :
    ∀ (k : ℕ) (t : List Bool),
      (p99Pg X k t).count false + 2 * k + c + 3 = (c + 3) * 2 ^ k + t.count false := by
  intro k
  induction k with
  | zero => intro t; simp [p99Pg]; omega
  | succ k ih =>
    intro t
    show (p99Pg X k (X (2 * k + 1) (p99Pg X k t))).count false + 2 * (k + 1) + c + 3 =
      (c + 3) * 2 ^ (k + 1) + t.count false
    have h1 := ih (X (2 * k + 1) (p99Pg X k t))
    have h2 := ih t
    rw [hc] at h1
    have e : (c + 3) * 2 ^ (k + 1) = 2 * ((c + 3) * 2 ^ k) := by ring
    rw [e]
    omega

theorem p99_key (X : ℕ → List Bool → List Bool) (hX : p99Good X)
    (hA : ∀ (j : ℕ) (t : List Bool), X j t = X j [] ++ t) (c : ℕ)
    (hc : ∀ (j : ℕ) (t : List Bool), (X j t).count false = j + c + t.count false) :
    ∀ (k : ℕ) (u v : List Bool), p99Pg X k (X (2 * k + 1) []) = u ++ false :: v →
    ∃ j : ℕ, 2 ^ j ≤ u.count false + 2 ∧ u.length ≤ 2 * u.count false + 1 ∧
      2 * u.count false ≤ u.length + 2 * j + 3 := by
  have bnd : ∀ (k : ℕ) (u v : List Bool), p99Pg X k (X (2 * k + 1) []) = u ++ false :: v →
      u.length ≤ 2 * u.count false + 1 ∧ 2 * u.count false ≤ u.length + 2 * k + 1 := by
    intro k u v e
    have h := p99_GW X hX k
    rw [e] at h
    have h2 := p99_Gex u v 0 _ _ h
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
    have hc0 := p99_Pcnt X c hc k (X (2 * k + 1) [])
    rw [hc, List.count_nil] at hc0
    have hm : 2 ^ k ≤ (c + 3) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    rw [p99_chain X hA k] at e
    have big : (p99Pg X k (X (2 * k + 1) [])).count false ≤ u.count false →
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

theorem p99_pow : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

theorem p99_sq : ∀ j : ℕ, (j + 3) * (j + 3) ≤ 9 * 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; nlinarith [ih, Nat.zero_le (j * j)]

theorem p99_lim (n p j : ℕ) (h1 : 2 ^ j ≤ n + 1) (h2 : p ≤ 2 * n) (h3 : 2 * n ≤ p + 2 * j + 4)
    (hn1 : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 72 / (ε * ε) < N) (hn : N ≤ n) :
    |(p:ℝ)/n - 2| < ε := by
  have f4 : (j + 3) * (j + 3) ≤ 9 * (n + 1) := le_trans (p99_sq j) (by omega)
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

theorem p99_goodD : p99Good p99D := by
  intro j a lo hi t h1 h2 h3
  show p99G a lo hi (false :: false ::
    p99r110 (j + 1) (true :: true :: false :: false :: false :: t))
  rw [p99_Gf, p99_Gf]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  apply p99_G110 (j + 1) _ lo hi _ (by push_cast; omega) (by omega)
  rw [p99_Gt, p99_Gt, p99_Gf, p99_Gf, p99_Gf]
  refine ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega,
    by push_cast; omega, by push_cast; omega, ?_⟩
  exact p99_Geq h3 (by push_cast; ring)

theorem p99_appD (j : ℕ) (t : List Bool) : p99D j t = p99D j [] ++ t := by
  unfold p99D
  rw [p99_rapp110 j (true :: true :: false :: false :: false :: t),
    p99_rapp110 j [true, true, false, false, false]]
  simp

theorem p99_cntD (j : ℕ) (t : List Bool) : (p99D j t).count false = j + 5 + t.count false := by
  unfold p99D
  simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide), p99_c110]
  omega

theorem p99_pre (k : ℕ) : ∃ s : List Bool, word (4 * k + 8) = word (4 * k + 4) ++ s := by
  refine ⟨p99Pg p99D k (p99D (2 * k + 3) []), ?_⟩
  have h : 4 * k + 8 = 4 * (k + 1) + 4 := by ring
  rw [h, p99_wordD k, p99_wordD (k + 1)]
  exact p99_chain p99D p99_appD k

theorem p99_pre_add (k : ℕ) : ∀ d : ℕ, ∃ s : List Bool,
    word (4 * (k + d) + 4) = word (4 * k + 4) ++ s := by
  intro d
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := p99_pre (k + d)
    have h : 4 * (k + (d + 1)) + 4 = 4 * (k + d) + 8 := by ring
    rw [h, hs', hs]
    exact ⟨s ++ s', by simp⟩

theorem p99_keyW (k : ℕ) (u v : List Bool) (e : word (4 * k + 4) = u ++ false :: v) :
    ∃ j : ℕ, 2 ^ j ≤ u.count false + 2 ∧ u.length ≤ 2 * u.count false + 1 ∧
      2 * u.count false ≤ u.length + 2 * j + 3 := by
  rw [p99_wordD] at e
  exact p99_key p99D p99_goodD p99_appD 5 p99_cntD k u v e

theorem p99_places_len : ∀ (l : List Bool) (q : ℕ),
    (places false q l).length = l.count false := by
  intro l
  induction l with
  | nil =>
    intro q
    rfl
  | cons c cs ih =>
    intro q
    cases c
    · show (q :: places false (q + 1) cs).length = (false :: cs).count false
      rw [List.length_cons, ih, List.count_cons_self]
    · show (places false (q + 1) cs).length = (true :: cs).count false
      rw [ih, List.count_cons_of_ne (by decide)]

theorem p99_places_pre (t : List Bool) : ∀ (l : List Bool) (q : ℕ),
    places false q l <+: places false q (l ++ t) := by
  intro l
  induction l with
  | nil =>
    intro q
    exact List.nil_prefix
  | cons c cs ih =>
    intro q
    cases c
    · exact (List.prefix_cons_inj q).mpr (ih (q + 1))
    · exact ih (q + 1)

theorem p99_places_spec : ∀ (l : List Bool) (q i p : ℕ),
    (places false q l)[i]? = some p →
    ∃ u v : List Bool, l = u ++ false :: v ∧ u.count false = i ∧ p = q + u.length := by
  intro l
  induction l with
  | nil =>
    intro q i p h
    rw [show places false q [] = [] from rfl] at h
    exact absurd h (by simp)
  | cons c cs ih =>
    intro q i p h
    cases c
    · have h' : (q :: places false (q + 1) cs)[i]? = some p := h
      rcases i with _ | i
      · rw [List.getElem?_cons_zero] at h'
        have hp := Option.some.inj h'
        exact ⟨[], cs, rfl, rfl, by simp [hp]⟩
      · rw [List.getElem?_cons_succ] at h'
        obtain ⟨u, v, h1, h2, h3⟩ := ih (q + 1) i p h'
        refine ⟨false :: u, v, by rw [h1]; rfl, ?_, ?_⟩
        · rw [List.count_cons_self, h2]
        · rw [List.length_cons]
          omega
    · have h' : (places false (q + 1) cs)[i]? = some p := h
      obtain ⟨u, v, h1, h2, h3⟩ := ih (q + 1) i p h'
      refine ⟨true :: u, v, by rw [h1]; rfl, ?_, ?_⟩
      · rw [List.count_cons_of_ne (by decide), h2]
      · rw [List.length_cons]
        omega

def p99a (n : ℕ) : ℕ := ((places false 1 (word (4 * n + 4)))[n - 1]?).getD 0

theorem p99_count (n : ℕ) : n + 1 ≤ (word (4 * n + 4)).count false := by
  rw [p99_wordD]
  have h := p99_Pcnt p99D 5 p99_cntD n (p99D (2 * n + 1) [])
  rw [p99_cntD, List.count_nil] at h
  have h2 := p99_pow n
  omega

theorem p99_get (n : ℕ) (hn : 1 ≤ n) :
    (places false 1 (word (4 * n + 4)))[n - 1]? = some (p99a n) := by
  have hc := p99_count n
  have hl := p99_places_len (word (4 * n + 4)) 1
  unfold p99a
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem p99_stable (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : n + 1 ≤ t) :
    (places false 1 (word (4 * t)))[n - 1]? = some (p99a n) := by
  have hc := p99_count n
  have hl := p99_places_len (word (4 * n + 4)) 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨s, hs⟩ := p99_pre_add n d
  obtain ⟨s2, hs2⟩ := p99_places_pre s (word (4 * n + 4)) 1
  have h : 4 * (n + 1 + d) = 4 * (n + d) + 4 := by ring
  rw [h, hs, ← hs2, List.getElem?_append_left (by omega)]
  exact p99_get n hn

theorem p99_nat (n : ℕ) (hn : 1 ≤ n) : ∃ j : ℕ, 2 ^ j ≤ n + 1 ∧ p99a n ≤ 2 * n ∧
    2 * n ≤ p99a n + 2 * j + 4 ∧ n ≤ p99a n := by
  obtain ⟨u, v, e, hu, hp⟩ := p99_places_spec _ 1 (n - 1) (p99a n) (p99_get n hn)
  obtain ⟨j, k1, k2, k3⟩ := p99_keyW n u v e
  have hcl := List.count_le_length (a := false) (l := u)
  exact ⟨j, by omega, by omega, by omega, by omega⟩

end A288730Corrected

open OMA.S_oeis_a288730 A288730Corrected Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288730.main := by
  refine ⟨p99a, ?_, ?_, ?_⟩
  · intro n hn
    unfold isPosition
    rw [Filter.eventually_atTop]
    exact ⟨n + 1, fun t ht => p99_stable n hn t ht⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (72 / (ε * ε))
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨j, k1, k2, k3, k4⟩ := p99_nat n (by omega)
    rw [Real.dist_eq]
    exact p99_lim n (p99a n) j k1 k2 k3 (by omega) ε hε N hN (by omega)
  · intro n hn
    obtain ⟨j, k1, k2, k3, k4⟩ := p99_nat n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have c1 : (p99a n : ℝ) ≤ 2 * n := by exact_mod_cast k2
    have c2 : (n : ℝ) ≤ p99a n := by exact_mod_cast k4
    have u1 : (p99a n : ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    have u2 : 1 ≤ (p99a n : ℝ) / n := by
      rw [le_div_iff₀ hpos]
      linarith
    constructor <;> linarith
