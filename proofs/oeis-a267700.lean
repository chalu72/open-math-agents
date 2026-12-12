import OMAStatements.S_oeis_a267700

import Mathlib

/-!
# OEIS A267700: a(n) = A267610(n - 1) + n for n >= 1

Both automata are Pascal's triangle mod 2 in disguise: the A160720 automaton sector by sector, Rule 182 through its OFF
cells. Both counts reduce to the numbers of odd entries of Pascal's rows.
-/

namespace A267700Corrected
open OMA.S_oeis_a267700

lemma q7_nbrs_card (x y : ℤ) (p : ℤ × ℤ → Prop) [DecidablePred p] :
    ((nbrs (x, y)).filter p).card =
      (if p (x+1, y+1) then 1 else 0) + (if p (x+1, y-1) then 1 else 0) +
      (if p (x-1, y+1) then 1 else 0) + (if p (x-1, y-1) then 1 else 0) := by
  rw [Finset.card_filter]
  simp only [nbrs]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or]; omega),
    Finset.sum_singleton]
  ring

/-- Pascal triangle mod 2 (Rule 90 from a single cell). -/
def q7_pas : ℕ → ℤ → Bool
  | 0 => fun i => decide (i = 0)
  | t + 1 => fun i => xor (q7_pas t (i - 1)) (q7_pas t (i + 1))

lemma q7_pas_supp (t : ℕ) (i : ℤ) (h : q7_pas t i = true) : -(t:ℤ) ≤ i ∧ i ≤ t ∧ (i + t) % 2 = 0 := by
  induction t generalizing i with
  | zero => simp [q7_pas] at h; subst h; simp
  | succ t ih =>
    simp only [q7_pas] at h
    by_cases h1 : q7_pas t (i - 1) = true
    · have := ih _ h1; push_cast; omega
    · have h2 : q7_pas t (i + 1) = true := by simp_all
      have := ih _ h2; push_cast; omega

lemma q7_cnt_right (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : -x < y) (h2 : y < x) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x-1, y+1) ∈ S then 1 else 0) + (if (x-1, y-1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e1 : ¬ (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e4 : (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e1, e2, e3, e4, false_and, true_and, if_false]
  ring

lemma q7_pas_neg (t : ℕ) (i : ℤ) : q7_pas t (-i) = q7_pas t i := by
  induction t generalizing i with
  | zero => simp [q7_pas]
  | succ t ih =>
    simp only [q7_pas]
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, ih, ih, Bool.xor_comm]

lemma q7_pas_top (t : ℕ) : q7_pas t t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h2 : q7_pas t ((t : ℤ) + 2) = false := by
      by_contra h; have := q7_pas_supp t _ (by simpa using h); omega
    simp only [q7_pas]
    rw [show ((t + 1 : ℕ) : ℤ) - 1 = t by push_cast; ring,
      show ((t + 1 : ℕ) : ℤ) + 1 = t + 2 by push_cast; ring, ih, h2]; rfl

lemma q7_pas_abs (a : ℤ) : q7_pas a.natAbs a = true := by
  have h := q7_pas_top a.natAbs
  rw [Int.natCast_natAbs] at h
  rcases le_or_gt 0 a with ha | ha
  · rwa [abs_of_nonneg ha] at h
  · rwa [abs_of_neg ha, q7_pas_neg] at h

def q7_E (c : ℤ × ℤ) : Bool := q7_pas c.1.natAbs c.2 || q7_pas c.2.natAbs c.1

def q7_On (n : ℕ) (c : ℤ × ℤ) : Prop := c.1.natAbs ≤ n ∧ c.2.natAbs ≤ n ∧ q7_E c = true

instance q7_decOn (n : ℕ) (c : ℤ × ℤ) : Decidable (q7_On n c) := by unfold q7_On; infer_instance

/-- q7_E is q7_pas of the longer coordinate. -/
lemma q7_E_eq (a b : ℤ) (h : b.natAbs ≤ a.natAbs) : q7_E (a, b) = q7_pas a.natAbs b := by
  unfold q7_E
  rcases Nat.lt_or_ge b.natAbs a.natAbs with h' | h'
  · have : q7_pas b.natAbs a = false := by
      by_contra hc; have := q7_pas_supp _ _ (by simpa using hc); omega
    simp [this]
  · have hab : b = a ∨ b = -a := by omega
    have hb : q7_pas b.natAbs a = true := by
      rcases hab with rfl | rfl
      · exact q7_pas_abs b
      · rw [Int.natAbs_neg]; exact q7_pas_abs a
    have ha : q7_pas a.natAbs b = true := by
      rcases hab with rfl | rfl
      · exact q7_pas_abs b
      · rw [q7_pas_neg]; exact q7_pas_abs a
    simp [ha, hb]

lemma q7_E_swap (a b : ℤ) : q7_E (a, b) = q7_E (b, a) := by unfold q7_E; exact Bool.or_comm _ _

lemma q7_E_eq' (a b : ℤ) (h : a.natAbs ≤ b.natAbs) : q7_E (a, b) = q7_pas b.natAbs a := by
  rw [q7_E_swap]; exact q7_E_eq b a h

lemma q7_E_par (a b : ℤ) (h : (a + b) % 2 ≠ 0) : q7_E (a, b) = false := by
  unfold q7_E
  have h1 : q7_pas a.natAbs b = false := by
    by_contra hc; have := q7_pas_supp _ _ (by simpa using hc); omega
  have h2 : q7_pas b.natAbs a = false := by
    by_contra hc; have := q7_pas_supp _ _ (by simpa using hc); omega
  simp [h1, h2]

lemma q7_mem_step (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    c ∈ step S ↔ c ∈ S ∨ ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S)).card = 1 := by
  unfold step
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨_, h⟩) <;> [exact Or.inl h; exact Or.inr h]
  · rintro (h | h)
    · exact Or.inl h
    · right; refine ⟨?_, h⟩
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h
      have hd' : d ∈ (nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S) := by rw [hd]; simp
      rw [Finset.mem_filter] at hd'
      refine ⟨d, hd'.2.2, ?_⟩
      have := hd'.1
      obtain ⟨x, y⟩ := c
      obtain ⟨u, v⟩ := d
      simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at this ⊢
      omega

/-- Region x > |y|. -/
lemma q7_key_R1 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : -x < y) (h2 : y < x) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_right S x y h1 h2]
  simp only [hS]
  by_cases hp : (x + y) % 2 = 0
  · have hn : x.natAbs = (x - 1).natAbs + 1 := by omega
    have e0 : q7_E (x, y) = q7_pas x.natAbs y := q7_E_eq x y (by omega)
    have e1 : q7_E (x - 1, y + 1) = q7_pas (x - 1).natAbs (y + 1) := q7_E_eq _ _ (by omega)
    have e2 : q7_E (x - 1, y - 1) = q7_pas (x - 1).natAbs (y - 1) := q7_E_eq _ _ (by omega)
    have hr : q7_pas x.natAbs y = xor (q7_pas (x - 1).natAbs (y - 1)) (q7_pas (x - 1).natAbs (y + 1)) := by
      rw [hn]; rfl
    have s1 : q7_pas (x - 1).natAbs (y + 1) = true → (y + 1).natAbs ≤ (x - 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    have s2 : q7_pas (x - 1).natAbs (y - 1) = true → (y - 1).natAbs ≤ (x - 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    simp only [q7_On, e0, e1, e2, hr]
    generalize q7_pas (x - 1).natAbs (y + 1) = A at *
    generalize q7_pas (x - 1).natAbs (y - 1) = B at *
    cases A <;> cases B <;> simp at s1 s2 ⊢ <;> (try split_ifs) <;> omega
  · have e0 := q7_E_par x y hp
    have e1 := q7_E_par (x - 1) (y + 1) (by omega)
    have e2 := q7_E_par (x - 1) (y - 1) (by omega)
    simp [q7_On, e0, e1, e2]

lemma q7_cnt_R2 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : x < y) (h2 : y < -x) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x + 1, y + 1) ∈ S then 1 else 0) + (if (x + 1, y - 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : ¬ (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_R2 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : x < y) (h2 : y < -x) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_R2 S x y h1 h2]
  simp only [hS]
  by_cases hp : (x + y) % 2 = 0
  · have hn : x.natAbs = (x + 1).natAbs + 1 := by omega
    have e0 : q7_E (x, y) = q7_pas x.natAbs y := q7_E_eq x y (by omega)
    have e1 : q7_E (x + 1, y + 1) = q7_pas (x + 1).natAbs (y + 1) := q7_E_eq _ _ (by omega)
    have e2 : q7_E (x + 1, y - 1) = q7_pas (x + 1).natAbs (y - 1) := q7_E_eq _ _ (by omega)
    have hr : q7_pas x.natAbs y = xor (q7_pas (x + 1).natAbs (y - 1)) (q7_pas (x + 1).natAbs (y + 1)) := by
      rw [hn]; rfl
    have s1 : q7_pas (x + 1).natAbs (y + 1) = true → (y + 1).natAbs ≤ (x + 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    have s2 : q7_pas (x + 1).natAbs (y - 1) = true → (y - 1).natAbs ≤ (x + 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    simp only [q7_On, e0, e1, e2, hr]
    generalize q7_pas (x + 1).natAbs (y + 1) = A at *
    generalize q7_pas (x + 1).natAbs (y - 1) = B at *
    cases A <;> cases B <;> simp at s1 s2 ⊢ <;> (try split_ifs) <;> omega
  · have e0 := q7_E_par x y hp
    have e1 := q7_E_par (x + 1) (y + 1) (by omega)
    have e2 := q7_E_par (x + 1) (y - 1) (by omega)
    simp [q7_On, e0, e1, e2]

lemma q7_cnt_R3 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : -y < x) (h2 : x < y) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x + 1, y - 1) ∈ S then 1 else 0) + (if (x - 1, y - 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : ¬ (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_R3 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : -y < x) (h2 : x < y) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_R3 S x y h1 h2]
  simp only [hS]
  by_cases hp : (x + y) % 2 = 0
  · have hn : y.natAbs = (y - 1).natAbs + 1 := by omega
    have e0 : q7_E (x, y) = q7_pas y.natAbs x := q7_E_eq' x y (by omega)
    have e1 : q7_E (x + 1, y - 1) = q7_pas (y - 1).natAbs (x + 1) := q7_E_eq' _ _ (by omega)
    have e2 : q7_E (x - 1, y - 1) = q7_pas (y - 1).natAbs (x - 1) := q7_E_eq' _ _ (by omega)
    have hr : q7_pas y.natAbs x = xor (q7_pas (y - 1).natAbs (x - 1)) (q7_pas (y - 1).natAbs (x + 1)) := by
      rw [hn]; rfl
    have s1 : q7_pas (y - 1).natAbs (x + 1) = true → (x + 1).natAbs ≤ (y - 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    have s2 : q7_pas (y - 1).natAbs (x - 1) = true → (x - 1).natAbs ≤ (y - 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    simp only [q7_On, e0, e1, e2, hr]
    generalize q7_pas (y - 1).natAbs (x + 1) = A at *
    generalize q7_pas (y - 1).natAbs (x - 1) = B at *
    cases A <;> cases B <;> simp at s1 s2 ⊢ <;> (try split_ifs) <;> omega
  · have e0 := q7_E_par x y hp
    have e1 := q7_E_par (x + 1) (y - 1) (by omega)
    have e2 := q7_E_par (x - 1) (y - 1) (by omega)
    simp [q7_On, e0, e1, e2]

lemma q7_cnt_R4 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : y < x) (h2 : x < -y) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x + 1, y + 1) ∈ S then 1 else 0) + (if (x - 1, y + 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : ¬ (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : ¬ (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_R4 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : y < x) (h2 : x < -y) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_R4 S x y h1 h2]
  simp only [hS]
  by_cases hp : (x + y) % 2 = 0
  · have hn : y.natAbs = (y + 1).natAbs + 1 := by omega
    have e0 : q7_E (x, y) = q7_pas y.natAbs x := q7_E_eq' x y (by omega)
    have e1 : q7_E (x + 1, y + 1) = q7_pas (y + 1).natAbs (x + 1) := q7_E_eq' _ _ (by omega)
    have e2 : q7_E (x - 1, y + 1) = q7_pas (y + 1).natAbs (x - 1) := q7_E_eq' _ _ (by omega)
    have hr : q7_pas y.natAbs x = xor (q7_pas (y + 1).natAbs (x - 1)) (q7_pas (y + 1).natAbs (x + 1)) := by
      rw [hn]; rfl
    have s1 : q7_pas (y + 1).natAbs (x + 1) = true → (x + 1).natAbs ≤ (y + 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    have s2 : q7_pas (y + 1).natAbs (x - 1) = true → (x - 1).natAbs ≤ (y + 1).natAbs := by
      intro h; have := q7_pas_supp _ _ h; omega
    simp only [q7_On, e0, e1, e2, hr]
    generalize q7_pas (y + 1).natAbs (x + 1) = A at *
    generalize q7_pas (y + 1).natAbs (x - 1) = B at *
    cases A <;> cases B <;> simp at s1 s2 ⊢ <;> (try split_ifs) <;> omega
  · have e0 := q7_E_par x y hp
    have e1 := q7_E_par (x + 1) (y + 1) (by omega)
    have e2 := q7_E_par (x - 1) (y + 1) (by omega)
    simp [q7_On, e0, e1, e2]

lemma q7_cnt_D1 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : 0 < x) (h2 : y = x) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x - 1, y - 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : ¬ (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : ¬ (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_D1 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : 0 < x) (h2 : y = x) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_D1 S x y h1 h2]
  simp only [hS]
  have e0 : q7_E (x, y) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]; first | exact q7_pas_abs x | (rw [q7_pas_neg]; exact q7_pas_abs x)
  have e1 : q7_E (x - 1, y - 1) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]
    first | exact q7_pas_abs _ | (rw [show -x + 1 = -(x - 1) by ring, q7_pas_neg]; exact q7_pas_abs _) | (rw [show -x - 1 = -(x + 1) by ring, q7_pas_neg]; exact q7_pas_abs _)
  simp only [q7_On, e0, e1]
  (try simp) <;> (try split_ifs) <;> omega

lemma q7_cnt_D2 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : x < 0) (h2 : y = x) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x + 1, y + 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : ¬ (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : ¬ (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_D2 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : x < 0) (h2 : y = x) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_D2 S x y h1 h2]
  simp only [hS]
  have e0 : q7_E (x, y) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]; first | exact q7_pas_abs x | (rw [q7_pas_neg]; exact q7_pas_abs x)
  have e1 : q7_E (x + 1, y + 1) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]
    first | exact q7_pas_abs _ | (rw [show -x + 1 = -(x - 1) by ring, q7_pas_neg]; exact q7_pas_abs _) | (rw [show -x - 1 = -(x + 1) by ring, q7_pas_neg]; exact q7_pas_abs _)
  simp only [q7_On, e0, e1]
  (try simp) <;> (try split_ifs) <;> omega

lemma q7_cnt_D3 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : 0 < x) (h2 : y = -x) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x - 1, y + 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : ¬ (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : ¬ (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : ¬ (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_D3 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : 0 < x) (h2 : y = -x) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_D3 S x y h1 h2]
  simp only [hS]
  have e0 : q7_E (x, y) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]; first | exact q7_pas_abs x | (rw [q7_pas_neg]; exact q7_pas_abs x)
  have e1 : q7_E (x - 1, y + 1) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]
    first | exact q7_pas_abs _ | (rw [show -x + 1 = -(x - 1) by ring, q7_pas_neg]; exact q7_pas_abs _) | (rw [show -x - 1 = -(x + 1) by ring, q7_pas_neg]; exact q7_pas_abs _)
  simp only [q7_On, e0, e1]
  (try simp) <;> (try split_ifs) <;> omega

lemma q7_cnt_D4 (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : x < 0) (h2 : y = -x) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      (if (x + 1, y - 1) ∈ S then 1 else 0) := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : ¬ (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : ¬ (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_D4 (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (x y : ℤ)
    (h1 : x < 0) (h2 : y = -x) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  rw [q7_cnt_D4 S x y h1 h2]
  simp only [hS]
  have e0 : q7_E (x, y) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]; first | exact q7_pas_abs x | (rw [q7_pas_neg]; exact q7_pas_abs x)
  have e1 : q7_E (x + 1, y - 1) = true := by
    rw [h2, q7_E_eq _ _ (by omega)]
    first | exact q7_pas_abs _ | (rw [show -x + 1 = -(x - 1) by ring, q7_pas_neg]; exact q7_pas_abs _) | (rw [show -x - 1 = -(x + 1) by ring, q7_pas_neg]; exact q7_pas_abs _)
  simp only [q7_On, e0, e1]
  (try simp) <;> (try split_ifs) <;> omega

lemma q7_cnt_O (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : x = 0) (h2 : y = 0) :
    ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card =
      0 := by
  rw [q7_nbrs_card]
  simp only [dist2]
  have e0 : ¬ (x+1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e1 : ¬ (x+1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  have e2 : ¬ (x-1)^2 + (y+1)^2 ≤ x^2 + y^2 := by nlinarith
  have e3 : ¬ (x-1)^2 + (y-1)^2 ≤ x^2 + y^2 := by nlinarith
  simp only [e0, e1, e2, e3, false_and, true_and, if_false]
  all_goals ring

lemma q7_key_O (n : ℕ) (S : Finset (ℤ × ℤ)) (x y : ℤ) (h1 : x = 0) (h2 : y = 0) :
    (q7_On n (x, y) ∨ ((nbrs (x, y)).filter (fun d => dist2 d ≤ dist2 (x, y) ∧ d ∈ S)).card = 1)
      ↔ q7_On (n + 1) (x, y) := by
  subst h1 h2
  have : q7_On n (0, 0) := ⟨by simp, by simp, rfl⟩
  have : q7_On (n + 1) (0, 0) := ⟨by simp, by simp, rfl⟩
  tauto

lemma q7_key (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : ∀ d, d ∈ S ↔ q7_On n d) (c : ℤ × ℤ) :
    (q7_On n c ∨ ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S)).card = 1) ↔ q7_On (n + 1) c := by
  obtain ⟨x, y⟩ := c
  rcases lt_trichotomy x y with hx | hx | hx <;> rcases lt_trichotomy x (-y) with hy | hy | hy <;>
    rcases lt_trichotomy x 0 with hz | hz | hz
  all_goals first
    | exact q7_key_O n S x y (by omega) (by omega)
    | exact q7_key_R1 n S hS x y (by omega) (by omega)
    | exact q7_key_R2 n S hS x y (by omega) (by omega)
    | exact q7_key_R3 n S hS x y (by omega) (by omega)
    | exact q7_key_R4 n S hS x y (by omega) (by omega)
    | exact q7_key_D1 n S hS x y (by omega) (by omega)
    | exact q7_key_D2 n S hS x y (by omega) (by omega)
    | exact q7_key_D3 n S hS x y (by omega) (by omega)
    | exact q7_key_D4 n S hS x y (by omega) (by omega)

theorem q7_mem_on (n : ℕ) (c : ℤ × ℤ) : c ∈ on (n + 1) ↔ q7_On n c := by
  induction n generalizing c with
  | zero =>
    obtain ⟨x, y⟩ := c
    simp only [on, Finset.mem_singleton, Prod.ext_iff, q7_On]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨by simp, by simp, rfl⟩
    · rintro ⟨h1, h2, -⟩; omega
  | succ n ih =>
    show c ∈ step (on (n + 1)) ↔ _
    have h := q7_key n (on (n + 1)) ih c
    rw [← ih c] at h
    rw [q7_mem_step]
    exact h

lemma q7_pas_choose (t k : ℕ) (hk : k ≤ t) :
    q7_pas t (2 * (k : ℤ) - t) = decide (t.choose k % 2 = 1) := by
  induction t generalizing k with
  | zero => interval_cases k; rfl
  | succ t ih =>
    rcases k with _ | k
    · rw [show 2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = -((t + 1 : ℕ) : ℤ) by push_cast; ring,
        q7_pas_neg, q7_pas_top]
      simp
    · by_cases h : k = t
      · subst h
        rw [show 2 * ((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
          q7_pas_top]
        simp
      · show xor (q7_pas t (2 * ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1))
          (q7_pas t (2 * ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1)) = _
        rw [show 2 * ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - t by push_cast; ring,
          show 2 * ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1 = 2 * ((k + 1 : ℕ) : ℤ) - t by
            push_cast; ring,
          ih k (by omega), ih (k + 1) (by omega), Nat.choose_succ_succ]
        rw [Bool.eq_iff_iff]
        simp
        omega

lemma q7_pas_choose' (t : ℕ) (i : ℤ) (h1 : -(t : ℤ) ≤ i) (h2 : i ≤ t) (hp : (i + t) % 2 = 0) :
    q7_pas t i = decide (t.choose ((t + i).toNat / 2) % 2 = 1) := by
  have := q7_pas_choose t ((t + i).toNat / 2) (by omega)
  rwa [show 2 * (((t + i).toNat / 2 : ℕ) : ℤ) - t = i by omega] at this

def q7_K (m : ℕ) : Finset ℕ := ((Finset.range (m + 1)).filter (fun k => m.choose k % 2 = 1)).erase 0

def q7_g (m k : ℕ) : ℤ × ℤ := if m < 2 * k then ((m : ℤ), 2 * (k : ℤ) - m) else ((m : ℤ) - 2 * k, (m : ℤ))

lemma q7_central_mod (j : ℕ) (h : 0 < j) : (2 * j).choose j % 2 = 0 := by
  have := Nat.two_dvd_centralBinom_of_one_le h
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  omega

lemma q7_shell (n : ℕ) :
    ((on (n + 2)).filter (fun c => 0 < c.1 ∧ 0 < c.2)).filter (fun c => ¬ q7_On n c) =
      (q7_K (n + 1)).image (q7_g (n + 1)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_image, q7_mem_on (n + 1), q7_K, Finset.mem_erase,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2, hE⟩, hx, hy⟩, hn⟩
    simp only [q7_On, not_and] at hn h1 h2 hx hy
    rcases le_or_gt y x with hxy | hxy
    · have e := q7_E_eq x y (by omega)
      have hX : x = n + 1 := by
        by_contra hc; exact hn (by omega) (by omega) hE
      rw [e] at hE
      have hs := q7_pas_supp _ _ hE
      rw [show x.natAbs = n + 1 by omega, q7_pas_choose' (n + 1) y (by omega) (by omega) (by omega)] at hE
      refine ⟨(((n + 1 : ℕ) : ℤ) + y).toNat / 2, ⟨by omega, by omega, by simpa using hE⟩, ?_⟩
      unfold q7_g; rw [if_pos (by omega)]; simp only [Prod.ext_iff]; omega
    · have e := q7_E_eq' x y (by omega)
      have hY : y = n + 1 := by
        by_contra hc; exact hn (by omega) (by omega) hE
      rw [e] at hE
      have hs := q7_pas_supp _ _ hE
      rw [show y.natAbs = n + 1 by omega, ← q7_pas_neg,
        q7_pas_choose' (n + 1) (-x) (by omega) (by omega) (by omega)] at hE
      refine ⟨(((n + 1 : ℕ) : ℤ) + -x).toNat / 2, ⟨by omega, by omega, by simpa using hE⟩, ?_⟩
      unfold q7_g; rw [if_neg (by omega)]; simp only [Prod.ext_iff]; omega
  · rintro ⟨k, ⟨hk0, hk1, hodd⟩, hg⟩
    have hk2 : 2 * k ≠ n + 1 := by
      intro h; have := q7_central_mod k (by omega); rw [show n + 1 = 2 * k by omega] at hodd; omega
    have hp := q7_pas_choose (n + 1) k (by omega)
    rw [hodd] at hp
    simp only [decide_true] at hp
    unfold q7_g at hg
    split_ifs at hg with hc
    · simp only [Prod.ext_iff] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have e := q7_E_eq ((n + 1 : ℕ) : ℤ) (2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ)) (by omega)
      rw [Int.natAbs_natCast] at e
      refine ⟨⟨⟨by omega, by omega, by rw [e, hp]⟩, by omega, by omega⟩, ?_⟩
      simp only [q7_On]; omega
    · simp only [Prod.ext_iff] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have e := q7_E_eq' (((n + 1 : ℕ) : ℤ) - 2 * k) ((n + 1 : ℕ) : ℤ) (by omega)
      rw [Int.natAbs_natCast] at e
      have e2 : q7_E (((n + 1 : ℕ) : ℤ) - 2 * k, ((n + 1 : ℕ) : ℤ)) = true := by
        rw [e, show ((n + 1 : ℕ) : ℤ) - 2 * k = -(2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ)) by ring,
          q7_pas_neg, hp]
      refine ⟨⟨⟨by omega, by omega, e2⟩, by omega, by omega⟩, ?_⟩
      simp only [q7_On]; omega

lemma q7_g_inj (m : ℕ) : Set.InjOn (q7_g m) (q7_K m : Set ℕ) := by
  intro k1 h1 k2 h2 h
  simp only [q7_K, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff] at h1 h2
  unfold q7_g at h
  split_ifs at h <;> simp only [Prod.ext_iff] at h <;> omega

lemma q7_a_succ (n : ℕ) :
    a (n + 1) = a n + (((Finset.range (n + 2)).filter (fun k => (n + 1).choose k % 2 = 1)).card - 1 : ℕ) := by
  unfold a
  rw [← Finset.card_filter_add_card_filter_not
    (s := (on (n + 1 + 1)).filter (fun c => 0 < c.1 ∧ 0 < c.2)) (fun c => q7_On n c)]
  have hQ : ((on (n + 1 + 1)).filter (fun c => 0 < c.1 ∧ 0 < c.2)).filter (fun c => q7_On n c) =
      (on (n + 1)).filter (fun c => 0 < c.1 ∧ 0 < c.2) := by
    ext c
    simp only [Finset.mem_filter, q7_mem_on]
    unfold q7_On
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨⟨by omega, by omega, h'.2.2⟩, h⟩, h'⟩
  rw [hQ, q7_shell n, Finset.card_image_of_injOn (q7_g_inj _), q7_K,
    Finset.card_erase_of_mem (by simp)]
  push_cast
  ring

lemma q7_r182_out (l c r : Bool) :
    ruleOut 182 l c r = true ↔
      (c = true ∧ (l = true ↔ r = true)) ∨ (c = false ∧ (l = true ∨ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma q7_r182_cell (t : ℕ) (i : ℤ) :
    cell 182 t i = (decide (-(t : ℤ) ≤ i ∧ i ≤ t) && !q7_pas (t + 1) i) := by
  induction t generalizing i with
  | zero =>
    simp only [cell]
    by_cases h : i = 0
    · subst h; rfl
    · rw [decide_eq_false h, decide_eq_false (by omega)]; rfl
  | succ t ih =>
    show ruleOut 182 (cell 182 t (i - 1)) (cell 182 t i) (cell 182 t (i + 1)) =
      (decide (-((t + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ ((t + 1 : ℕ) : ℤ)) &&
        !xor (q7_pas (t + 1) (i - 1)) (q7_pas (t + 1) (i + 1)))
    rw [ih, ih, ih, Bool.eq_iff_iff, q7_r182_out]
    have sA := q7_pas_supp (t + 1) i
    have sB := q7_pas_supp (t + 1) (i - 1)
    have sC := q7_pas_supp (t + 1) (i + 1)
    have tB : i - 1 = -((t + 1 : ℕ) : ℤ) → q7_pas (t + 1) (i - 1) = true := by
      intro h; rw [h, q7_pas_neg]; exact q7_pas_top _
    have tC : i + 1 = ((t + 1 : ℕ) : ℤ) → q7_pas (t + 1) (i + 1) = true := by
      intro h; rw [h]; exact q7_pas_top _
    generalize q7_pas (t + 1) i = A at *
    generalize q7_pas (t + 1) (i - 1) = B at *
    generalize q7_pas (t + 1) (i + 1) = C at *
    push_cast at *
    cases A <;> cases B <;> cases C <;> simp at sA sB sC tB tC ⊢ <;> omega

lemma q7_r182_count (n : ℕ) :
    onCount 182 n + ((Finset.range (2 * n + 1)).filter (fun j : ℕ => q7_pas (n + 1) ((j : ℤ) - n))).card =
      2 * n + 1 := by
  unfold onCount
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ j ∈ Finset.range (2 * n + 1), 1
  swap
  · simp
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [q7_r182_cell, decide_eq_true (by omega)]
  cases q7_pas (n + 1) ((j : ℤ) - n) <;> rfl

lemma q7_r182_odd (n : ℕ) :
    ((Finset.range (n + 2)).filter (fun k => Odd ((n + 1).choose k))).card =
      ((Finset.range (2 * n + 1)).filter (fun j : ℕ => q7_pas (n + 1) ((j : ℤ) - n))).card + 2 := by
  set T := (Finset.range (n + 2)).filter (fun k => Odd ((n + 1).choose k)) with hT
  have h0 : 0 ∈ T := by simp [hT]
  have h1 : n + 1 ∈ T.erase 0 := by simp [hT]
  have himg : (Finset.range (2 * n + 1)).filter (fun j : ℕ => q7_pas (n + 1) ((j : ℤ) - n)) =
      ((T.erase 0).erase (n + 1)).image (fun k => 2 * k - 1) := by
    ext j
    simp only [hT, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_erase,
      Nat.odd_iff]
    constructor
    · rintro ⟨hj, hp⟩
      have hs := q7_pas_supp _ _ hp
      push_cast at hs
      refine ⟨(j + 1) / 2, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      have hc := q7_pas_choose (n + 1) ((j + 1) / 2) (by omega)
      rw [show 2 * (((j + 1) / 2 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = (j : ℤ) - n by omega, hp] at hc
      exact of_decide_eq_true hc.symm
    · rintro ⟨k, ⟨hk1, hk0, hk2, hodd⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      have hc := q7_pas_choose (n + 1) k (by omega)
      push_cast at hc
      rw [show ((2 * k - 1 : ℕ) : ℤ) - n = 2 * (k : ℤ) - (n + 1) by omega, hc]
      exact decide_eq_true hodd
  rw [himg, Finset.card_image_of_injOn (by
      intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_erase] at ha hb
      simp only at h
      omega),
    Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0]
  have : 2 ≤ T.card := by
    have := Finset.card_erase_of_mem h0
    have := Finset.card_pos.mpr ⟨_, h1⟩
    omega
  omega

lemma q7_row_count (n : ℕ) : onCount 182 n +
    ((Finset.range (n+2)).filter (fun k => Odd ((n+1).choose k))).card = 2*n+3 := by
  rw [q7_r182_odd]; have := q7_r182_count n; omega

lemma q7_sum_form (n : ℕ) :
    a n = (∑ k ∈ Finset.range n, ((2 * k + 1 : ℤ) - onCount 182 k)) + n := by
  induction n with
  | zero =>
    show ((({(0, 0)} : Finset (ℤ × ℤ)).filter (fun c => 0 < c.1 ∧ 0 < c.2)).card : ℤ) = _
    simp
  | succ n ih =>
    rw [q7_a_succ, ih, Finset.sum_range_succ]
    have hr := q7_row_count n
    have hf : (Finset.range (n + 2)).filter (fun k => (n + 1).choose k % 2 = 1) =
        (Finset.range (n + 2)).filter (fun k => Odd ((n + 1).choose k)) := by
      simp only [Nat.odd_iff]
    have hpos : 1 ≤ ((Finset.range (n + 2)).filter (fun k => Odd ((n + 1).choose k))).card :=
      Finset.card_pos.mpr ⟨0, by simp⟩
    rw [hf]
    push_cast
    omega

theorem q7_main_all : ∀ n : ℕ, a n = A267610 (n - 1) + n := by
  intro n
  rw [q7_sum_form]
  rcases n with _ | m
  · have h := q7_row_count 0
    have hc : ((Finset.range (0 + 2)).filter (fun k => Odd ((0 + 1).choose k))).card = 2 := by decide
    show (∑ k ∈ Finset.range 0, ((2 * k + 1 : ℤ) - onCount 182 k)) + ((0 : ℕ) : ℤ) = A267610 0 + ((0 : ℕ) : ℤ)
    simp only [A267610, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    omega
  · rfl

end A267700Corrected

open OMA.S_oeis_a267700 A267700Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a267700.main := by
  intro n _
  exact q7_main_all n

