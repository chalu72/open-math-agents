import OMAStatements.S_oeis_a109196

import Mathlib

/-!
# OEIS A109196: Irwin's formula, with the index of A025565 in the third equality shifted by one

With T(n,h) the number of three-step walks of length n ending at height h and c(n) = T(n,0) the central trinomial
coefficients: 4 a(n) = 3^n + (-1)^n - 2 c(n), AB n = 3 c(n-1) - c(n) and (n+1) hyperC n = c(n) + c(n-1). The
hypergeometric sums are identified termwise with multinomial expressions for T, so no summation certificates are used.
-/

namespace A109196Corrected
open OMA.S_oeis_a109196

def qT (n : ℕ) (h : ℤ) : ℚ := ((walks n h).1 : ℚ)

lemma qT_zero (h : ℤ) : qT 0 h = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0 <;> simp [qT, walks, hh]

lemma qT_succ (n : ℕ) (h : ℤ) : qT (n+1) h = qT n (h-1) + qT n h + qT n (h+1) := by
  simp only [qT, walks]; push_cast; ring

lemma qT_symm : ∀ (n : ℕ) (h : ℤ), qT n (-h) = qT n h := by
  intro n
  induction n with
  | zero => intro h; simp only [qT_zero, neg_eq_zero]
  | succ n ih =>
    intro h
    rw [qT_succ, qT_succ, show -h - 1 = -(h+1) by ring, show -h + 1 = -(h-1) by ring, ih, ih, ih]
    ring

lemma qT_diff : ∀ (n : ℕ) (h : ℤ),
    (h:ℚ) * qT (n+1) h = ((n:ℚ)+1) * (qT n (h-1) - qT n (h+1)) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [qT_succ, qT_zero, qT_zero, qT_zero]
    rcases eq_or_ne h 1 with rfl | h1
    · norm_num
    rcases eq_or_ne h 0 with rfl | h0
    · norm_num
    rcases eq_or_ne h (-1) with rfl | hm
    · norm_num
    have e1 : h - 1 ≠ 0 := fun e => h1 (by omega)
    have e2 : h + 1 ≠ 0 := fun e => hm (by omega)
    simp [e1, e2, h0]
  | succ n ih =>
    intro h
    have a1 := ih (h-1)
    have a2 := ih h
    have a3 := ih (h+1)
    have b1 := qT_succ n (h-1)
    have b3 := qT_succ n (h+1)
    simp only [sub_add_cancel, add_sub_cancel_right] at a1 a3 b1 b3
    push_cast at a1 a3 ⊢
    rw [qT_succ (n+1) h]
    linear_combination a1 + a2 + a3 - ((n:ℚ)+1) * (b1 - b3)

def qIF (z : ℤ) : ℚ := if z < 0 then 0 else 1 / (z.toNat.factorial : ℚ)

lemma qIF_neg (z : ℤ) (h : z < 0) : qIF z = 0 := if_pos h

lemma qIF_nat (m : ℕ) : qIF (m:ℤ) = 1 / (m.factorial : ℚ) := by
  simp [qIF]

lemma qIF_rec (z : ℤ) : (z:ℚ) * qIF z = qIF (z-1) := by
  by_cases hz : z < 0
  · rw [qIF_neg z hz, qIF_neg (z-1) (by omega)]; ring
  · lift z to ℕ using (by omega)
    cases z with
    | zero => simp [qIF]
    | succ m =>
      rw [show ((m+1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, qIF_nat, qIF_nat,
        Nat.factorial_succ]
      have hf : (m.factorial : ℚ) ≠ 0 := by positivity
      have hm : (m:ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp

def qM (n : ℕ) (h k : ℤ) : ℚ :=
  (n.factorial : ℚ) * qIF k * qIF (k+h) * qIF ((n:ℤ) - 2*k - h)

lemma qM_pascal (n : ℕ) (h k : ℤ) :
    qM (n+1) h k = qM n h k + qM n (h-1) k + qM n (h+1) (k-1) := by
  have r1 := qIF_rec k
  have r2 := qIF_rec (k+h)
  have r3 := qIF_rec (((n+1:ℕ):ℤ) - 2*k - h)
  simp only [qM]
  rw [show k + (h-1) = k + h - 1 by ring,
      show (n:ℤ) - 2*k - (h-1) = ((n+1:ℕ):ℤ) - 2*k - h by push_cast; ring,
      show k - 1 + (h+1) = k + h by ring,
      show (n:ℤ) - 2*(k-1) - (h+1) = ((n+1:ℕ):ℤ) - 2*k - h by push_cast; ring,
      show (n:ℤ) - 2*k - h = ((n+1:ℕ):ℤ) - 2*k - h - 1 by push_cast; ring,
      ← r1, ← r2, ← r3, Nat.factorial_succ]
  push_cast
  ring

lemma q_shift (f : ℤ → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, f ((k:ℤ) - 1)
      = f (-1) + ∑ k ∈ Finset.range N, f (k:ℤ) - f ((N:ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show ((N+1:ℕ):ℤ) - 1 = (N:ℤ) by push_cast; ring]
    ring

lemma qT_closed (N : ℕ) : ∀ (n : ℕ) (h : ℤ), (n:ℤ) < 2*(N:ℤ) + h →
    qT n h = ∑ k ∈ Finset.range N, qM n h (k:ℤ) := by
  intro n
  induction n with
  | zero =>
    intro h hh
    rw [qT_zero]
    by_cases h0 : h = 0
    · subst h0
      rw [if_pos rfl, Finset.sum_eq_single 0]
      · simp [qM, qIF]
      · intro k _ hk
        simp only [qM]
        rw [qIF_neg (((0:ℕ):ℤ) - 2*(k:ℤ) - 0) (by push_cast; omega)]
        ring
      · intro hN
        exact absurd (Finset.mem_range.mpr (by omega)) hN
    · rw [if_neg h0]
      symm
      apply Finset.sum_eq_zero
      intro k _
      simp only [qM]
      by_cases hk : (k:ℤ) + h < 0
      · rw [qIF_neg _ hk]; ring
      · rw [qIF_neg (((0:ℕ):ℤ) - 2*(k:ℤ) - h) (by push_cast; omega)]; ring
  | succ n ih =>
    intro h hh
    push_cast at hh
    rw [qT_succ, ih (h-1) (by omega), ih h (by omega), ih (h+1) (by omega)]
    have sh := q_shift (fun k => qM n (h+1) k) N
    beta_reduce at sh
    have z1 : qM n (h+1) (-1) = 0 := by
      simp only [qM]; rw [qIF_neg (-1) (by norm_num)]; ring
    have z2 : qM n (h+1) ((N:ℤ) - 1) = 0 := by
      simp only [qM]
      rw [qIF_neg ((n:ℤ) - 2*((N:ℤ)-1) - (h+1)) (by omega)]; ring
    rw [z1, z2] at sh
    have hp : ∀ k ∈ Finset.range N,
        qM (n+1) h (k:ℤ) = qM n h k + qM n (h-1) k + qM n (h+1) ((k:ℤ)-1) :=
      fun k _ => qM_pascal n h k
    rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_add_distrib, sh]
    ring

lemma q_poch_succ (v : ℚ) (j : ℕ) : poch v (j+1) = poch v j * (v + j) := rfl

lemma q_poch_IF (n : ℕ) : ∀ m : ℕ,
    poch (-(n:ℚ)) m = (-1)^m * (n.factorial : ℚ) * qIF ((n:ℤ) - (m:ℤ)) := by
  intro m
  induction m with
  | zero =>
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [show (n:ℤ) - ((0:ℕ):ℤ) = (n:ℤ) by simp, qIF_nat, pow_zero]
    simp only [poch]
    field_simp
  | succ m ih =>
    have r := qIF_rec ((n:ℤ) - (m:ℤ))
    rw [q_poch_succ, ih, show (n:ℤ) - ((m+1:ℕ):ℤ) = (n:ℤ) - (m:ℤ) - 1 by push_cast; ring, ← r]
    push_cast
    ring

lemma q_poch_IF' (n m : ℕ) (v : ℚ) (z : ℤ) (hv : v = -(n:ℚ)) (hz : z = (n:ℤ) - (m:ℤ)) :
    poch v m = (-1)^m * (n.factorial : ℚ) * qIF z := by
  subst hv hz; exact q_poch_IF n m

lemma q_poch2 : ∀ j : ℕ, poch 2 j = ((j+1).factorial : ℚ) := by
  intro j
  induction j with
  | zero => simp [poch]
  | succ j ih =>
    rw [q_poch_succ, ih, Nat.factorial_succ (j+1)]
    push_cast
    ring

lemma q_poch_half (n : ℕ) : ∀ j : ℕ,
    poch ((1-(n:ℚ))/2) j * poch (-(n:ℚ)/2) j * 4^j = poch (-(n:ℚ)) (2*j) := by
  intro j
  induction j with
  | zero => simp [poch]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by ring, q_poch_succ, q_poch_succ, q_poch_succ, q_poch_succ, ← ih]
    push_cast
    ring

lemma q_term (m j : ℕ) (hj : j ≤ m+1) :
    poch (1-((m+1:ℕ):ℚ)) j * poch ((1-((m+1:ℕ):ℚ))/2) j * poch (-((m+1:ℕ):ℚ)/2) j /
       (poch 2 j * poch (-((m+1:ℕ):ℚ)-1) j * j.factorial) * 4^j
    = (qM (m+1+1) 1 j - 2*((m:ℚ)+2)/((m:ℚ)+1) * qM (m+1) 2 ((j:ℤ)-1) + qM m 1 ((j:ℤ)-1))
        / ((m:ℚ)+2) := by
  have h1 : poch (1-((m+1:ℕ):ℚ)) j = (-1)^j * (m.factorial:ℚ) * qIF ((m:ℤ) - (j:ℤ)) :=
    q_poch_IF' m j _ _ (by push_cast; ring) rfl
  have h2 := q_poch_half (m+1) j
  have h3 : poch (-((m+1:ℕ):ℚ)) (2*j)
      = (-1)^(2*j) * ((m+1).factorial:ℚ) * qIF ((m:ℤ) + 1 - 2*(j:ℤ)) :=
    q_poch_IF' (m+1) (2*j) _ _ rfl (by push_cast; ring)
  have h4 := q_poch2 j
  have h5 : poch (-((m+1:ℕ):ℚ)-1) j
      = (-1)^j * ((m+1+1).factorial:ℚ) * qIF ((m:ℤ) + 2 - (j:ℤ)) :=
    q_poch_IF' (m+1+1) j _ _ (by push_cast; ring) (by push_cast; ring)
  have ex : ∀ z : ℤ, z = (m:ℤ) + 1 - 2*(j:ℤ) → qIF z = qIF ((m:ℤ) + 1 - 2*(j:ℤ)) :=
    fun z hz => by rw [hz]
  have x1 := ex (((m+1+1:ℕ):ℤ) - 2*(j:ℤ) - 1) (by push_cast; ring)
  have x2 := ex (((m+1:ℕ):ℤ) - 2*((j:ℤ)-1) - 2) (by push_cast; ring)
  have x3 := ex ((m:ℤ) - 2*((j:ℤ)-1) - 1) (by ring)
  have j0 : qIF (j:ℤ) = 1/(j.factorial:ℚ) := qIF_nat j
  have j1 : qIF ((j:ℤ)+1) = 1/((j+1).factorial:ℚ) := by
    have := qIF_nat (j+1); push_cast at this; exact this
  have j1' : qIF ((j:ℤ)-1+2) = 1/((j+1).factorial:ℚ) := by
    rw [← j1]; congr 1; ring
  have j0' : qIF ((j:ℤ)-1+1) = 1/(j.factorial:ℚ) := by
    rw [← j0]; congr 1; ring
  have jm : qIF ((j:ℤ)-1) = (j:ℚ) * (1/(j.factorial:ℚ)) := by
    rw [← qIF_rec (j:ℤ), j0, Int.cast_natCast]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (m:ℤ) + 2 - (j:ℤ) = (d:ℤ) := ⟨m+2-j, by omega⟩
  have hy : qIF ((m:ℤ) + 2 - (j:ℤ)) ≠ 0 := by
    rw [hd, qIF_nat]; positivity
  have ra := qIF_rec ((m:ℤ) + 2 - (j:ℤ))
  have rb := qIF_rec ((m:ℤ) + 2 - (j:ℤ) - 1)
  have hmj : qIF ((m:ℤ) - (j:ℤ))
      = ((m:ℚ)+1-j) * (((m:ℚ)+2-j) * qIF ((m:ℤ) + 2 - (j:ℤ))) := by
    rw [show (m:ℤ) - (j:ℤ) = (m:ℤ) + 2 - (j:ℤ) - 1 - 1 by ring, ← rb, ← ra]
    push_cast
    ring
  have hjf : (j.factorial:ℚ) ≠ 0 := by positivity
  have hj1f : ((j+1).factorial:ℚ) = ((j:ℚ)+1) * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hmf : (m.factorial:ℚ) ≠ 0 := by positivity
  have hm1 : ((m+1).factorial:ℚ) = ((m:ℚ)+1) * m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm2 : ((m+1+1).factorial:ℚ) = ((m:ℚ)+2) * (((m:ℚ)+1) * m.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have he : ((-1:ℚ))^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have he2 : ((-1:ℚ))^(2*j) = 1 := by rw [pow_mul]; norm_num
  have hmm : (m:ℚ)+1 ≠ 0 := by positivity
  have hmm2 : (m:ℚ)+2 ≠ 0 := by positivity
  have hjj : (j:ℚ)+1 ≠ 0 := by positivity
  have L : poch (1-((m+1:ℕ):ℚ)) j * poch ((1-((m+1:ℕ):ℚ))/2) j * poch (-((m+1:ℕ):ℚ)/2) j /
       (poch 2 j * poch (-((m+1:ℕ):ℚ)-1) j * j.factorial) * 4^j
     = poch (1-((m+1:ℕ):ℚ)) j *
        (poch ((1-((m+1:ℕ):ℚ))/2) j * poch (-((m+1:ℕ):ℚ)/2) j * 4^j) /
       (poch 2 j * poch (-((m+1:ℕ):ℚ)-1) j * j.factorial) := by ring
  rw [L, h2, h3, h1, h4, h5, hmj, he2]
  simp only [qM]
  rw [x1, x2, x3, j0, j1, j1', j0', jm, hj1f, hm1, hm2]
  field_simp
  ring

lemma q_hyperC (m : ℕ) : hyperC (m+1) = (qT (m+1) 0 + qT m 0) / ((m:ℚ)+2) := by
  unfold hyperC
  refine (Finset.sum_congr rfl (fun j hj => q_term m j
    (by have := Finset.mem_range.mp hj; omega))).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 := qT_closed (m+1+1) (m+1+1) 1 (by push_cast; omega)
  have s2 := qT_closed (m+1+1) (m+1) 2 (by push_cast; omega)
  have s3 := qT_closed (m+1+1) m 1 (by push_cast; omega)
  have sh2 := q_shift (fun k => qM (m+1) 2 k) (m+1+1)
  have sh3 := q_shift (fun k => qM m 1 k) (m+1+1)
  beta_reduce at sh2 sh3
  have z2a : qM (m+1) 2 (-1) = 0 := by
    simp only [qM]; rw [qIF_neg (-1) (by norm_num)]; ring
  have z3a : qM m 1 (-1) = 0 := by
    simp only [qM]; rw [qIF_neg (-1) (by norm_num)]; ring
  have z2b : qM (m+1) 2 (((m+1+1:ℕ):ℤ) - 1) = 0 := by
    simp only [qM]
    rw [qIF_neg (((m+1:ℕ):ℤ) - 2*(((m+1+1:ℕ):ℤ) - 1) - 2) (by push_cast; omega)]; ring
  have z3b : qM m 1 (((m+1+1:ℕ):ℤ) - 1) = 0 := by
    simp only [qM]
    rw [qIF_neg ((m:ℤ) - 2*(((m+1+1:ℕ):ℤ) - 1) - 1) (by push_cast; omega)]; ring
  rw [z2a, z2b, ← s2] at sh2
  rw [z3a, z3b, ← s3] at sh3
  rw [sh2, sh3, ← s1]
  have E1 : qT (m+1+1) 1 = ((m:ℚ)+2) * (qT (m+1) 0 - qT (m+1) 2) := by
    have h := qT_diff (m+1) 1
    rw [show (1:ℤ) - 1 = 0 by norm_num, show (1:ℤ) + 1 = 2 by norm_num] at h
    push_cast at h
    linear_combination h
  have E2 : qT (m+1+1) 1 = qT (m+1) 0 + qT (m+1) 1 + qT (m+1) 2 := by
    have h := qT_succ (m+1) 1
    rw [show (1:ℤ) - 1 = 0 by norm_num, show (1:ℤ) + 1 = 2 by norm_num] at h
    exact h
  have E3 : qT (m+1) 1 = ((m:ℚ)+1) * (qT m 0 - qT m 2) := by
    have h := qT_diff m 1
    rw [show (1:ℤ) - 1 = 0 by norm_num, show (1:ℤ) + 1 = 2 by norm_num] at h
    push_cast at h
    linear_combination h
  have E4 : qT (m+1) 1 = qT m 0 + qT m 1 + qT m 2 := by
    have h := qT_succ m 1
    rw [show (1:ℤ) - 1 = 0 by norm_num, show (1:ℤ) + 1 = 2 by norm_num] at h
    exact h
  have E5 : qT (m+1) 0 = qT m 0 + 2 * qT m 1 := by
    have h := qT_succ m 0
    have s := qT_symm m 1
    rw [show (0:ℤ) - 1 = -1 by norm_num, show (0:ℤ) + 1 = 1 by norm_num, s] at h
    linarith
  have hA : ((m:ℚ)+3) * qT (m+1+1) 1 = ((m:ℚ)+2) * (2 * qT (m+1) 0 + qT (m+1) 1) := by
    linear_combination E1 + ((m:ℚ)+2) * E2
  have hT : ((m:ℚ)+2) * qT (m+1) 1 = ((m:ℚ)+1) * (2 * qT m 0 + qT m 1) := by
    linear_combination E3 + ((m:ℚ)+1) * E4
  have key : ((m:ℚ)+1) * qT (m+1+1) 1 - 2*((m:ℚ)+2) * qT (m+1) 2 + ((m:ℚ)+1) * qT m 1
      = ((m:ℚ)+1) * (qT (m+1) 0 + qT m 0) := by
    linear_combination (-2) * E1 + hA + hT - ((m:ℚ)+1) * E5
  have hmm : (m:ℚ)+1 ≠ 0 := by positivity
  have fin : qT (m+1+1) 1 - 2*((m:ℚ)+2)/((m:ℚ)+1) * qT (m+1) 2 + qT m 1
      = qT (m+1) 0 + qT m 0 := by
    field_simp
    linear_combination key
  rw [← fin]
  ring

lemma q_b3 (m : ℕ) : (b025565 (m+1+1) : ℚ) = qT (m+1) 0 + qT m 0 := by
  have h : b025565 (m+1+1) = central (m+1) + central m := by simp [b025565]
  rw [h]; push_cast; rfl

lemma qT_van : ∀ (n : ℕ) (h : ℤ), (n:ℤ) < h → qT n h = 0 := by
  intro n
  induction n with
  | zero => intro h hh; rw [qT_zero, if_neg (by push_cast at hh; omega)]
  | succ n ih =>
    intro h hh
    push_cast at hh
    rw [qT_succ, ih (h-1) (by omega), ih h (by omega), ih (h+1) (by omega)]
    ring

def qS (n : ℕ) (h : ℤ) : ℚ := ((walks n h).2 : ℚ)

lemma qS_zero (h : ℤ) : qS 0 h = 0 := by simp [qS, walks]

lemma qS_succ (n : ℕ) (h : ℤ) :
    qS (n+1) h = qS n (h-1) + qS n h + qS n (h+1) + (if h = 1 then qT n (h-1) else 0) := by
  by_cases hh : h = 1 <;> simp [qS, qT, walks, hh]

def qG (N n : ℕ) (m : ℤ) : ℚ := ∑ j ∈ Finset.range N, qT n (m + 2*(j:ℤ))

lemma qG_succ (N n : ℕ) (m : ℤ) : qG N (n+1) m = qG N n (m-1) + qG N n m + qG N n (m+1) := by
  simp only [qG]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [qT_succ, show m + 2*(j:ℤ) - 1 = m - 1 + 2*(j:ℤ) by ring,
    show m + 2*(j:ℤ) + 1 = m + 1 + 2*(j:ℤ) by ring]

lemma qG_tel (N n : ℕ) (m : ℤ) :
    qG N n (m+2) = qG N n m - qT n m + qT n (m + 2*(N:ℤ)) := by
  simp only [qG]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show m + 2 + 2*(N:ℤ) = m + 2*((N+1:ℕ):ℤ) by push_cast; ring]
    ring

lemma qS_form (N : ℕ) : ∀ (n : ℕ), (n:ℤ) < 2*(N:ℤ) → ∀ h : ℤ,
    qS n h = qG N n (if 1 ≤ h then h else 2 - h) := by
  intro n
  induction n with
  | zero =>
    intro _ h
    rw [qS_zero]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [qT_zero, if_neg]
    split_ifs <;> omega
  | succ n ih =>
    intro hn h
    push_cast at hn
    have ih' := ih (by omega)
    rw [qS_succ, ih' (h-1), ih' h, ih' (h+1), qG_succ]
    rcases lt_trichotomy h 1 with h1 | h1 | h1
    · have c1 : ¬ (1 ≤ h - 1) := by omega
      have c2 : ¬ (1 ≤ h) := by omega
      have c3 : (if 1 ≤ h + 1 then h + 1 else 2 - (h + 1)) = 2 - (h + 1) := by
        split_ifs <;> omega
      have c4 : ¬ (h = 1) := by omega
      rw [if_neg c1, if_neg c2, c3, if_neg c4,
        show 2 - (h-1) = 2 - h + 1 by ring, show 2 - (h+1) = 2 - h - 1 by ring]
      ring
    · subst h1
      have t := qG_tel N n 0
      rw [qT_van n (0 + 2*(N:ℤ)) (by omega)] at t
      norm_num at t ⊢
      linarith
    · have c1 : 1 ≤ h - 1 := by omega
      have c2 : 1 ≤ h := by omega
      have c3 : 1 ≤ h + 1 := by omega
      have c4 : ¬ (h = 1) := by omega
      rw [if_pos c1, if_pos c2, if_pos c3, if_neg c4]
      ring

lemma qG_zero_pos (N : ℕ) (m : ℤ) (hm : 0 < m) : qG N 0 m = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [qT_zero, if_neg (by omega)]

lemma qG_pow (N : ℕ) : ∀ (n : ℕ), (n:ℤ) + 1 < 2*(N:ℤ) →
    qG N n 0 + qG N n 2 + 2 * qG N n 1 = 3^n ∧ qG N n 0 + qG N n 2 - 2 * qG N n 1 = (-1)^n := by
  intro n
  induction n with
  | zero =>
    intro hn
    have t := qG_tel N 0 0
    rw [qT_van 0 (0 + 2*(N:ℤ)) (by push_cast; omega), qT_zero, if_pos rfl] at t
    norm_num at t
    rw [qG_zero_pos N 2 (by norm_num)] at t ⊢
    rw [qG_zero_pos N 1 (by norm_num)]
    constructor <;> norm_num <;> linarith
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨i1, i2⟩ := ih (by omega)
    have g0 := qG_succ N n 0
    have g1 := qG_succ N n 1
    have g2 := qG_succ N n 2
    have ta := qG_tel N n (-1)
    have tb := qG_tel N n 1
    rw [qT_van n (-1 + 2*(N:ℤ)) (by omega), qT_symm n 1] at ta
    rw [qT_van n (1 + 2*(N:ℤ)) (by omega)] at tb
    norm_num at g0 g1 g2 ta tb
    constructor
    · rw [pow_succ]; linarith
    · rw [pow_succ]; linarith

lemma q_a (n : ℕ) : 4 * (a n : ℚ) = 3^n + (-1)^n - 2 * qT n 0 := by
  have f := qS_form (n+1) n (by push_cast; omega) 0
  rw [if_neg (by norm_num)] at f
  obtain ⟨p1, p2⟩ := qG_pow (n+1) n (by push_cast; omega)
  have t := qG_tel (n+1) n 0
  rw [qT_van n (0 + 2*((n+1:ℕ):ℤ)) (by push_cast; omega)] at t
  norm_num at t f
  have ha : (a n : ℚ) = qS n 0 := rfl
  rw [ha, f]
  linarith

def qK (n : ℕ) (p : ℤ) (j : ℕ) : ℚ :=
  (-1)^j * ((n.factorial:ℚ) * qIF (j:ℤ) * qIF ((n:ℤ) - (j:ℤ))) *
    (((2*(n-j)).factorial:ℚ) * qIF (p - (j:ℤ)) * qIF (2*(n:ℤ) - (j:ℤ) - p))

def qL (n : ℕ) (p : ℤ) (j : ℕ) : ℚ :=
  (-1)^j * ((n.factorial:ℚ) * qIF (j:ℤ) * qIF ((n:ℤ) - (j:ℤ))) *
    (((2*(n-j)+2).factorial:ℚ) * qIF (p - (j:ℤ)) * qIF (2*(n:ℤ) + 2 - (j:ℤ) - p))

lemma qK_van (n : ℕ) (p : ℤ) (j : ℕ) (h : n < j) : qK n p j = 0 := by
  simp only [qK]; rw [qIF_neg ((n:ℤ) - (j:ℤ)) (by omega)]; ring

lemma qK3 (n : ℕ) (p : ℤ) (j : ℕ) :
    qK n p j + 2 * qK n (p-1) j + qK n (p-2) j = qL n p j := by
  by_cases hj : j ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have r1 := qIF_rec (p - (j:ℤ))
    have r2 := qIF_rec (p - (j:ℤ) - 1)
    have r3 := qIF_rec (2*((j+d:ℕ):ℤ) + 2 - (j:ℤ) - p)
    have r4 := qIF_rec (2*((j+d:ℕ):ℤ) + 2 - (j:ℤ) - p - 1)
    have hf : ((2*d+2).factorial:ℚ) = (2*(d:ℚ)+2)*(2*(d:ℚ)+1)*((2*d).factorial:ℚ) := by
      rw [show 2*d+2 = (2*d+1)+1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    simp only [qK, qL, Nat.add_sub_cancel_left]
    rw [show p - 1 - (j:ℤ) = p - (j:ℤ) - 1 by ring,
      show p - 2 - (j:ℤ) = p - (j:ℤ) - 1 - 1 by ring,
      show 2*((j+d:ℕ):ℤ) - (j:ℤ) - p = 2*((j+d:ℕ):ℤ) + 2 - (j:ℤ) - p - 1 - 1 by ring,
      show 2*((j+d:ℕ):ℤ) - (j:ℤ) - (p-1) = 2*((j+d:ℕ):ℤ) + 2 - (j:ℤ) - p - 1 by ring,
      show 2*((j+d:ℕ):ℤ) - (j:ℤ) - (p-2) = 2*((j+d:ℕ):ℤ) + 2 - (j:ℤ) - p by ring,
      ← r2, ← r1, ← r4, ← r3, hf]
    push_cast
    ring
  · simp only [qK, qL]
    rw [qIF_neg ((n:ℤ) - (j:ℤ)) (by omega)]
    ring

lemma qKS (n : ℕ) (p : ℤ) (j : ℕ) :
    qK (n+1) p (j+1) = qL n p (j+1) - qK n (p-1) j := by
  have rj := qIF_rec ((j+1:ℕ):ℤ)
  rw [show ((j+1:ℕ):ℤ) - 1 = (j:ℤ) by push_cast; ring] at rj
  have rw' := qIF_rec ((n:ℤ) - (j:ℤ))
  simp only [qK, qL, Nat.add_sub_add_right]
  rw [show ((n+1:ℕ):ℤ) - ((j+1:ℕ):ℤ) = (n:ℤ) - (j:ℤ) by push_cast; ring,
    show (n:ℤ) - ((j+1:ℕ):ℤ) = (n:ℤ) - (j:ℤ) - 1 by push_cast; ring,
    show p - 1 - (j:ℤ) = p - ((j+1:ℕ):ℤ) by push_cast; ring,
    show 2*(n:ℤ) + 2 - ((j+1:ℕ):ℤ) - p = 2*((n+1:ℕ):ℤ) - ((j+1:ℕ):ℤ) - p by push_cast; ring,
    show 2*(n:ℤ) - (j:ℤ) - (p-1) = 2*((n+1:ℕ):ℤ) - ((j+1:ℕ):ℤ) - p by push_cast; ring,
    ← rj, Nat.factorial_succ n, pow_succ]
  rcases Nat.lt_trichotomy j n with h | h | h
  · rw [show 2*(n-(j+1))+2 = 2*(n-j) by omega, ← rw']
    push_cast
    ring
  · subst h
    rw [qIF_neg ((j:ℤ) - (j:ℤ) - 1) (by omega)]
    push_cast
    ring
  · rw [qIF_neg ((n:ℤ) - (j:ℤ) - 1) (by omega), qIF_neg ((n:ℤ) - (j:ℤ)) (by omega)]
    ring

lemma qKZ (n : ℕ) (p : ℤ) : qK (n+1) p 0 = qL n p 0 := by
  have hf : (n.factorial:ℚ) ≠ 0 := by positivity
  have hn : (n:ℚ) + 1 ≠ 0 := by positivity
  simp only [qK, qL, Nat.sub_zero]
  rw [show 2*(n+1) = 2*n+2 by ring,
    show ((n+1:ℕ):ℤ) - ((0:ℕ):ℤ) = ((n+1:ℕ):ℤ) by simp, qIF_nat (n+1),
    show (n:ℤ) - ((0:ℕ):ℤ) = (n:ℤ) by simp, qIF_nat n,
    show 2*((n+1:ℕ):ℤ) - ((0:ℕ):ℤ) - p = 2*(n:ℤ) + 2 - ((0:ℕ):ℤ) - p by push_cast; ring,
    Nat.factorial_succ n]
  push_cast
  field_simp

lemma qK_sum (N n : ℕ) (hn : n < N) (p : ℤ) :
    ∑ j ∈ Finset.range (N+1), qK (n+1) p j
      = ∑ j ∈ Finset.range (N+1), qK n p j + ∑ j ∈ Finset.range (N+1), qK n (p-1) j
        + ∑ j ∈ Finset.range (N+1), qK n (p-2) j := by
  have hL : ∑ j ∈ Finset.range (N+1), qL n p j
      = ∑ j ∈ Finset.range (N+1), qK n p j + 2 * ∑ j ∈ Finset.range (N+1), qK n (p-1) j
        + ∑ j ∈ Finset.range (N+1), qK n (p-2) j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (qK3 n p j).symm)
  have hS : ∀ j ∈ Finset.range N, qK (n+1) p (j+1) = qL n p (j+1) - qK n (p-1) j :=
    fun j _ => qKS n p j
  have h1 : ∑ j ∈ Finset.range (N+1), qK (n+1) p j
      = ∑ j ∈ Finset.range (N+1), qL n p j - ∑ j ∈ Finset.range N, qK n (p-1) j := by
    rw [Finset.sum_range_succ' (fun j => qK (n+1) p j), Finset.sum_range_succ' (fun j => qL n p j),
      qKZ, Finset.sum_congr rfl hS, Finset.sum_sub_distrib]
    ring
  have h2 := Finset.sum_range_succ (fun j => qK n (p-1) j) N
  rw [qK_van n (p-1) N hn] at h2
  rw [h1, hL, h2]
  ring

lemma qK_closed (N : ℕ) : ∀ (n : ℕ), n ≤ N → ∀ h : ℤ,
    qT n h = ∑ j ∈ Finset.range (N+1), qK n ((n:ℤ) + h) j := by
  intro n
  induction n with
  | zero =>
    intro _ h
    rw [qT_zero, Finset.sum_eq_single 0]
    · by_cases h0 : h = 0
      · subst h0; simp [qK, qIF]
      · rw [if_neg h0]
        simp only [qK]
        rcases lt_or_gt_of_ne h0 with hl | hg
        · rw [qIF_neg (((0:ℕ):ℤ) + h - ((0:ℕ):ℤ)) (by push_cast; omega)]; ring
        · rw [qIF_neg (2*((0:ℕ):ℤ) - ((0:ℕ):ℤ) - (((0:ℕ):ℤ) + h)) (by push_cast; omega)]; ring
    · intro j _ hj
      exact qK_van 0 _ j (by omega)
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  | succ n ih =>
    intro hn h
    have ih' := ih (by omega)
    rw [qT_succ, ih' (h-1), ih' h, ih' (h+1), qK_sum N n (by omega),
      show ((n+1:ℕ):ℤ) + h - 1 = (n:ℤ) + h by push_cast; ring,
      show ((n+1:ℕ):ℤ) + h - 2 = (n:ℤ) + (h-1) by push_cast; ring,
      show ((n+1:ℕ):ℤ) + h = (n:ℤ) + (h+1) by push_cast; ring]
    ring

lemma q_odd : ∀ n : ℕ,
    (2:ℚ)^n * (oddProduct n : ℚ) * (n.factorial:ℚ) = ((2*n).factorial:ℚ) := by
  intro n
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
      Nat.factorial_succ n]
    simp only [oddProduct]
    push_cast
    linear_combination (2*(n:ℚ)+2)*(2*(n:ℚ)+1) * ih

lemma q_poch_halfG (n : ℕ) : ∀ j : ℕ,
    poch (1/2-(n:ℚ)) j * poch (-(n:ℚ)) j * 4^j = poch (-((2*n:ℕ):ℚ)) (2*j) := by
  intro j
  induction j with
  | zero => simp [poch]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by ring, q_poch_succ, q_poch_succ, q_poch_succ, q_poch_succ, ← ih]
    push_cast
    ring

lemma q_Bterm (n j : ℕ) (hj : j ≤ n) :
    poch (-(n:ℚ)) j * poch (-(n:ℚ)) j / (poch (1/2-(n:ℚ)) j * j.factorial) * (1/4)^j
      * (((2*n).factorial:ℚ) / ((n.factorial:ℚ) * n.factorial)) = qK n (n:ℤ) j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hP : poch (-((j+d:ℕ):ℚ)) j = (-1)^j * ((j+d).factorial:ℚ) * qIF (d:ℤ) :=
    q_poch_IF' (j+d) j _ _ rfl (by push_cast; ring)
  have hH := q_poch_halfG (j+d) j
  have hQ : poch (-((2*(j+d):ℕ):ℚ)) (2*j)
      = (-1)^(2*j) * ((2*(j+d)).factorial:ℚ) * qIF ((2*d:ℕ):ℤ) :=
    q_poch_IF' (2*(j+d)) (2*j) _ _ rfl (by push_cast; ring)
  have he2 : ((-1:ℚ))^(2*j) = 1 := by rw [pow_mul]; norm_num
  rw [qIF_nat] at hP hQ
  rw [hP, hQ, he2] at hH
  have he : ((-1:ℚ))^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hjd : ((j+d).factorial:ℚ) ≠ 0 := by positivity
  have hd : (d.factorial:ℚ) ≠ 0 := by positivity
  have h2d : ((2*d).factorial:ℚ) ≠ 0 := by positivity
  have h2n : ((2*(j+d)).factorial:ℚ) ≠ 0 := by positivity
  have hjf : (j.factorial:ℚ) ≠ 0 := by positivity
  have h4 : (4:ℚ)^j ≠ 0 := by positivity
  have hne : (-1:ℚ)^j * ((j+d).factorial:ℚ) * (1/(d.factorial:ℚ)) * 4^j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero he hjd) (one_div_ne_zero hd)) h4
  have hPh : poch (1/2-((j+d:ℕ):ℚ)) j = ((2*(j+d)).factorial:ℚ) * (1/((2*d).factorial:ℚ))
      / ((-1)^j * ((j+d).factorial:ℚ) * (1/(d.factorial:ℚ)) * 4^j) := by
    rw [eq_div_iff hne]; linear_combination hH
  rw [hP, hPh]
  simp only [qK, Nat.add_sub_cancel_left]
  rw [show ((j+d:ℕ):ℤ) - (j:ℤ) = (d:ℤ) by push_cast; ring,
    show 2*((j+d:ℕ):ℤ) - (j:ℤ) - ((j+d:ℕ):ℤ) = (d:ℤ) by push_cast; ring,
    qIF_nat, qIF_nat, one_div_pow]
  rcases Nat.even_or_odd j with ev | od
  · rw [ev.neg_one_pow]; field_simp
  · rw [od.neg_one_pow]; field_simp

lemma q_Aterm (m j : ℕ) (hj : j ≤ m+1) :
    poch (1-((m+1:ℕ):ℚ)) j * poch (-((m+1:ℕ):ℚ)) j / (poch (1/2-((m+1:ℕ):ℚ)) j * j.factorial)
      * (1/4)^j * (((2*(m+1)).factorial:ℚ) / (((m+1).factorial:ℚ) * (m+1).factorial))
      = qL m ((m+1:ℕ):ℤ) j := by
  rcases Nat.lt_or_ge m j with hlt | hle
  · obtain rfl : j = m+1 := by omega
    have h0 : poch (1-((m+1:ℕ):ℚ)) (m+1)
        = (-1)^(m+1) * (m.factorial:ℚ) * qIF ((m:ℤ) - ((m+1:ℕ):ℤ)) :=
      q_poch_IF' m (m+1) _ _ (by push_cast; ring) rfl
    simp only [qL]
    rw [h0, qIF_neg ((m:ℤ) - ((m+1:ℕ):ℤ)) (by push_cast; omega)]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hP1 : poch (1-((j+d+1:ℕ):ℚ)) j = (-1)^j * ((j+d).factorial:ℚ) * qIF (d:ℤ) :=
      q_poch_IF' (j+d) j _ _ (by push_cast; ring) (by push_cast; ring)
    have hP : poch (-((j+d+1:ℕ):ℚ)) j
        = (-1)^j * ((j+d+1).factorial:ℚ) * qIF ((d+1:ℕ):ℤ) :=
      q_poch_IF' (j+d+1) j _ _ rfl (by push_cast; ring)
    have hH := q_poch_halfG (j+d+1) j
    have hQ : poch (-((2*(j+d+1):ℕ):ℚ)) (2*j)
        = (-1)^(2*j) * ((2*(j+d+1)).factorial:ℚ) * qIF ((2*d+2:ℕ):ℤ) :=
      q_poch_IF' (2*(j+d+1)) (2*j) _ _ rfl (by push_cast; ring)
    have he2 : ((-1:ℚ))^(2*j) = 1 := by rw [pow_mul]; norm_num
    rw [qIF_nat] at hP1 hP hQ
    rw [hP, hQ, he2] at hH
    have he : ((-1:ℚ))^j ≠ 0 := pow_ne_zero _ (by norm_num)
    have hjd : ((j+d).factorial:ℚ) ≠ 0 := by positivity
    have hjd1 : ((j+d+1).factorial:ℚ) ≠ 0 := by positivity
    have hd : (d.factorial:ℚ) ≠ 0 := by positivity
    have hd1 : ((d+1).factorial:ℚ) ≠ 0 := by positivity
    have h2d : ((2*d+2).factorial:ℚ) ≠ 0 := by positivity
    have h2n : ((2*(j+d+1)).factorial:ℚ) ≠ 0 := by positivity
    have hjf : (j.factorial:ℚ) ≠ 0 := by positivity
    have h4 : (4:ℚ)^j ≠ 0 := by positivity
    have hne : (-1:ℚ)^j * ((j+d+1).factorial:ℚ) * (1/((d+1).factorial:ℚ)) * 4^j ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero he hjd1) (one_div_ne_zero hd1)) h4
    have hPh : poch (1/2-((j+d+1:ℕ):ℚ)) j
        = ((2*(j+d+1)).factorial:ℚ) * (1/((2*d+2).factorial:ℚ))
          / ((-1)^j * ((j+d+1).factorial:ℚ) * (1/((d+1).factorial:ℚ)) * 4^j) := by
      rw [eq_div_iff hne]; linear_combination hH
    rw [hP1, hP, hPh]
    simp only [qL, Nat.add_sub_cancel_left]
    rw [show ((j+d:ℕ):ℤ) - (j:ℤ) = (d:ℤ) by push_cast; ring,
      show ((j+d+1:ℕ):ℤ) - (j:ℤ) = ((d+1:ℕ):ℤ) by push_cast; ring,
      show 2*((j+d:ℕ):ℤ) + 2 - (j:ℤ) - ((j+d+1:ℕ):ℤ) = ((d+1:ℕ):ℤ) by push_cast; ring,
      qIF_nat, qIF_nat, qIF_nat, one_div_pow]
    rcases Nat.even_or_odd j with ev | od
    · rw [ev.neg_one_pow]; field_simp
    · rw [od.neg_one_pow]; field_simp

lemma qT_E5 (m : ℕ) : qT (m+1) 0 = qT m 0 + 2 * qT m 1 := by
  have h := qT_succ m 0
  have s := qT_symm m 1
  rw [show (0:ℤ) - 1 = -1 by norm_num, show (0:ℤ) + 1 = 1 by norm_num, s] at h
  linarith

lemma q_B (n : ℕ) :
    ((2*n).factorial:ℚ) / ((n.factorial:ℚ) * n.factorial) * B n = qT n 0 := by
  have c := qK_closed n n le_rfl 0
  rw [add_zero] at c
  rw [c, B, gauss, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]
  exact q_Bterm n j (by have := Finset.mem_range.mp hj; omega)

lemma q_A (m : ℕ) :
    ((2*(m+1)).factorial:ℚ) / (((m+1).factorial:ℚ) * (m+1).factorial) * A (m+1)
      = qT (m+1) 0 + qT m 0 := by
  have c1 := qK_closed (m+1) m (by omega) 1
  have c0 := qK_closed (m+1) m (by omega) 0
  have cm := qK_closed (m+1) m (by omega) (-1)
  have hs : ∑ j ∈ Finset.range (m+1+1), qL m ((m+1:ℕ):ℤ) j
      = qT m 1 + 2 * qT m 0 + qT m (-1) := by
    rw [c1, c0, cm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← qK3 m ((m+1:ℕ):ℤ) j, show ((m+1:ℕ):ℤ) = (m:ℤ) + 1 by push_cast; ring,
      show (m:ℤ) + 1 - 1 = (m:ℤ) + 0 by ring, show (m:ℤ) + 1 - 2 = (m:ℤ) + -1 by ring]
  have E5 := qT_E5 m
  have sy := qT_symm m 1
  have hr : qT (m+1) 0 + qT m 0 = ∑ j ∈ Finset.range (m+1+1), qL m ((m+1:ℕ):ℤ) j := by
    rw [hs, sy, E5]; ring
  rw [hr, A, gauss, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]
  exact q_Aterm m j (by have := Finset.mem_range.mp hj; omega)

lemma q_AB (k : ℕ) : AB (k+1+1) = 3 * qT (k+1) 0 - qT (k+1+1) 0 := by
  have o := q_odd (k+1+1)
  have hA := q_A (k+1)
  have hB := q_B (k+1+1)
  have hf : ((k+1+1).factorial:ℚ) ≠ 0 := by positivity
  have hx : ((2*(k+1+1)).factorial:ℚ) / (((k+1+1).factorial:ℚ) * (k+1+1).factorial)
      = 2^(k+1+1) * (oddProduct (k+1+1) : ℚ) / ((k+1+1).factorial:ℚ) := by
    rw [← o]; field_simp
  rw [hx] at hA hB
  rw [AB]
  linear_combination 3 * hA - 4 * hB

lemma q_b2 (k : ℕ) : ((b103872 k : ℤ) : ℚ) = 3 * qT (k+1) 0 - qT (k+1+1) 0 := by
  simp only [b103872]; push_cast; rfl

end A109196Corrected

open OMA.S_oeis_a109196 A109196Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a109196.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  have h2 : AB (k+1+1) = 3 * qT (k+1) 0 - qT (k+1+1) 0 := q_AB k
  have h3 : hyperC (k+1+1) = (qT (k+1+1) 0 + qT (k+1) 0) / ((k:ℚ)+3) := by
    rw [q_hyperC (k+1)]; push_cast; ring
  have h1 := q_a (k+1+1)
  have hk : (k:ℚ) + 3 ≠ 0 := by positivity
  have e : 3*(((k+1+1:ℕ):ℚ)+1) * ((qT (k+1+1) 0 + qT (k+1) 0) / ((k:ℚ)+3))
      = 3 * (qT (k+1+1) 0 + qT (k+1) 0) := by
    have hc : ((k+1+1:ℕ):ℚ)+1 = (k:ℚ)+3 := by push_cast; ring
    rw [hc]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, h3, e]; linarith
  · rw [h2, show k + 1 + 1 - 2 = k by omega, q_b2]
  · rw [h3, q_b3 (k+1)]; push_cast; ring
