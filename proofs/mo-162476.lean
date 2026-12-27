import OMAStatements.S_mo_162476

import Mathlib

/-!
# MO 162476: an n × n × n array with line sums 0, …, 3n² − 1 exists for every n ≥ 2

Following a comment by siddsg7 in issue 164426: any three tables F(i,j), G(i,k), H(j,k) of prescribed line sums
with compatible margins are realised by a cube supported on the three anchor planes (inclusion–exclusion), and
the tables are taken of the form 3·(position) + digit. Here, with indices mod n: F(i,j) = 3(ni + j) + d₂(i+j),
G(i,k) = 3(ni + (i+k)) + b(2i+k), H(j,k) = 3(n(j+k+1) + j) + b(2j+k+2), where b(0) is 2 for even n and 1 for odd n,
b(v) is 0 for odd v ≥ 1 and 2 for even v ≥ 1, and d₂(s) = 3 − b(s) − b(s+1). The margins agree by translation; the
three digits at the same position are distinct, so the 3n² values are distinct and fill 0, …, 3n² − 1.
-/

namespace Mo162476Corrected
open OMA.S_mo_162476

def p479_b (N v : ℕ) : ℕ := if v = 0 then (if N % 2 = 0 then 2 else 1) else if v % 2 = 1 then 0 else 2

def p479_dig (m : ℕ) (d : Fin 3) (s : Fin (m + 2)) : ℕ :=
  if d = 2 then 3 - p479_b (m + 2) s.val - p479_b (m + 2) (s + 1).val
  else if d = 1 then p479_b (m + 2) s.val else p479_b (m + 2) (s + 1).val

theorem p479_b_le (N v : ℕ) : p479_b N v ≤ 2 := by
  unfold p479_b
  split_ifs <;> omega

theorem p479_val_succ (m : ℕ) (s : Fin (m + 2)) :
    (s + 1).val = if m + 2 ≤ s.val + 1 then s.val + 1 - (m + 2) else s.val + 1 := by
  rw [Fin.val_add_eq_ite, Fin.val_one]

theorem p479_b_adj (m : ℕ) (s : Fin (m + 2)) :
    p479_b (m + 2) s.val ≠ p479_b (m + 2) (s + 1).val := by
  have hs := s.isLt
  have hv := p479_val_succ m s
  generalize (s + 1).val = w at hv
  generalize s.val = v at hv hs
  unfold p479_b
  split_ifs at hv ⊢ <;> omega

theorem p479_b_range (N : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ v ∈ Finset.range k, p479_b N v) + N % 2 = k + k % 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one]
    unfold p479_b
    rw [if_pos rfl]
    split_ifs <;> omega
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have h : p479_b N k = if k % 2 = 1 then 0 else 2 := by
      unfold p479_b
      rw [if_neg (by omega)]
    rw [h]
    split_ifs <;> omega

theorem p479_b_sum (m : ℕ) : ∑ s : Fin (m + 2), p479_b (m + 2) s.val = m + 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun v => p479_b (m + 2) v) (m + 2)]
  have h := p479_b_range (m + 2) (m + 2) (by omega)
  omega

theorem p479_dig_le (m : ℕ) (d : Fin 3) (s : Fin (m + 2)) : p479_dig m d s ≤ 2 := by
  have h1 := p479_b_le (m + 2) s.val
  have h2 := p479_b_le (m + 2) (s + 1).val
  have h3 := p479_b_adj m s
  unfold p479_dig
  split_ifs <;> omega

theorem p479_fin3 (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by
  revert d
  decide

theorem p479_dig_inj (m : ℕ) (d d' : Fin 3) (s : Fin (m + 2)) (h : p479_dig m d s = p479_dig m d' s) :
    d = d' := by
  have h1 := p479_b_le (m + 2) s.val
  have h2 := p479_b_le (m + 2) (s + 1).val
  have h3 := p479_b_adj m s
  have e0 : p479_dig m 0 s = p479_b (m + 2) (s + 1).val := rfl
  have e1 : p479_dig m 1 s = p479_b (m + 2) s.val := rfl
  have e2 : p479_dig m 2 s = 3 - p479_b (m + 2) s.val - p479_b (m + 2) (s + 1).val := rfl
  rcases p479_fin3 d with rfl | rfl | rfl <;> rcases p479_fin3 d' with rfl | rfl | rfl <;>
    first | rfl | (exfalso; omega)

theorem p479_dig_sum (m : ℕ) (d : Fin 3) : ∑ s : Fin (m + 2), p479_dig m d s = m + 2 := by
  have hb := p479_b_sum m
  have hb1 : ∑ s : Fin (m + 2), p479_b (m + 2) (s + 1).val = m + 2 := by
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 2))) (fun s => p479_b (m + 2) s.val)).trans hb
  rcases p479_fin3 d with rfl | rfl | rfl
  · exact hb1
  · exact hb
  · have h3 : ∑ s : Fin (m + 2), (p479_dig m 2 s + p479_b (m + 2) s.val + p479_b (m + 2) (s + 1).val)
        = ∑ _s : Fin (m + 2), 3 := by
      apply Finset.sum_congr rfl
      intro s _
      have h1 := p479_b_le (m + 2) s.val
      have h2 := p479_b_le (m + 2) (s + 1).val
      have h3 := p479_b_adj m s
      have e2 : p479_dig m 2 s = 3 - p479_b (m + 2) s.val - p479_b (m + 2) (s + 1).val := rfl
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb, hb1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h3
    omega

theorem p479_dig_suml (m : ℕ) (d : Fin 3) (x : Fin (m + 2)) :
    ∑ y : Fin (m + 2), p479_dig m d (x + y) = m + 2 := by
  exact (Equiv.sum_comp (Equiv.addLeft x) (fun s => p479_dig m d s)).trans (p479_dig_sum m d)

theorem p479_dig_sumr (m : ℕ) (d : Fin 3) (y : Fin (m + 2)) :
    ∑ x : Fin (m + 2), p479_dig m d (x + y) = m + 2 := by
  exact (Equiv.sum_comp (Equiv.addRight y) (fun s => p479_dig m d s)).trans (p479_dig_sum m d)

def p479_dl (n : ℕ) (o x : Fin n) : ℤ := if x = o then 1 else 0

theorem p479_dl_sum (n : ℕ) (o : Fin n) : ∑ x : Fin n, p479_dl n o x = 1 := by
  unfold p479_dl
  rw [Finset.sum_ite_eq' Finset.univ o (fun _ => (1 : ℤ)), if_pos (Finset.mem_univ o)]

def p479_fill (n : ℕ) (o : Fin n) (F G H : Fin n → Fin n → ℤ) (i j k : Fin n) : ℤ :=
  p479_dl n o k * F i j + p479_dl n o j * G i k + p479_dl n o i * H j k
    - p479_dl n o j * p479_dl n o k * (∑ y : Fin n, F i y)
    - p479_dl n o i * p479_dl n o k * (∑ x : Fin n, F x j)
    - p479_dl n o i * p479_dl n o j * (∑ x : Fin n, G x k)
    + p479_dl n o i * p479_dl n o j * p479_dl n o k * (∑ x : Fin n, ∑ y : Fin n, F x y)

theorem p479_fill3 (n : ℕ) (o : Fin n) (F G H : Fin n → Fin n → ℤ)
    (h1 : ∀ i : Fin n, ∑ k : Fin n, G i k = ∑ j : Fin n, F i j)
    (h2 : ∀ j : Fin n, ∑ k : Fin n, H j k = ∑ i : Fin n, F i j) (i j : Fin n) :
    ∑ k : Fin n, p479_fill n o F G H i j k = F i j := by
  have hs : ∑ k : Fin n, ∑ x : Fin n, G x k = ∑ x : Fin n, ∑ y : Fin n, F x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => h1 x)
  unfold p479_fill
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, p479_dl_sum, h1, h2, hs]
  ring

theorem p479_fill2 (n : ℕ) (o : Fin n) (F G H : Fin n → Fin n → ℤ)
    (h3 : ∀ k : Fin n, ∑ j : Fin n, H j k = ∑ i : Fin n, G i k) (i k : Fin n) :
    ∑ j : Fin n, p479_fill n o F G H i j k = G i k := by
  have hs : ∑ j : Fin n, ∑ x : Fin n, F x j = ∑ x : Fin n, ∑ y : Fin n, F x y := Finset.sum_comm
  unfold p479_fill
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, p479_dl_sum, h3, hs]
  ring

theorem p479_fill1 (n : ℕ) (o : Fin n) (F G H : Fin n → Fin n → ℤ) (j k : Fin n) :
    ∑ i : Fin n, p479_fill n o F G H i j k = H j k := by
  unfold p479_fill
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, p479_dl_sum]
  ring

def p479_X (m : ℕ) (d : Fin 3) (u v : Fin (m + 2)) : Fin (m + 2) := if d = 0 then u + v + 1 else u

def p479_Y (m : ℕ) (d : Fin 3) (u v : Fin (m + 2)) : Fin (m + 2) :=
  if d = 2 then v else if d = 1 then u + v else u

def p479_tab (m : ℕ) (d : Fin 3) (u v : Fin (m + 2)) : ℕ :=
  3 * ((m + 2) * (p479_X m d u v).val + (p479_Y m d u v).val) + p479_dig m d (p479_X m d u v + p479_Y m d u v)

theorem p479_decode (N x y x' y' : ℕ) (hy : y < N) (hy' : y' < N) (h : N * x + y = N * x' + y') :
    x = x' ∧ y = y' := by
  have hx : x = x' := by
    rcases Nat.lt_trichotomy x x' with hlt | heq | hgt
    · have h1 : N * (x + 1) ≤ N * x' := Nat.mul_le_mul_left N hlt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · exact heq
    · have h1 : N * (x' + 1) ≤ N * x := Nat.mul_le_mul_left N hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  subst hx
  exact ⟨rfl, by omega⟩

theorem p479_tab_inj (m : ℕ) (d d' : Fin 3) (u v u' v' : Fin (m + 2))
    (h : p479_tab m d u v = p479_tab m d' u' v') : d = d' ∧ u = u' ∧ v = v' := by
  unfold p479_tab at h
  have hd := p479_dig_le m d (p479_X m d u v + p479_Y m d u v)
  have hd' := p479_dig_le m d' (p479_X m d' u' v' + p479_Y m d' u' v')
  have hq : (m + 2) * (p479_X m d u v).val + (p479_Y m d u v).val
      = (m + 2) * (p479_X m d' u' v').val + (p479_Y m d' u' v').val := by omega
  have hr : p479_dig m d (p479_X m d u v + p479_Y m d u v)
      = p479_dig m d' (p479_X m d' u' v' + p479_Y m d' u' v') := by omega
  obtain ⟨hX, hY⟩ := p479_decode (m + 2) _ _ _ _ (p479_Y m d u v).isLt (p479_Y m d' u' v').isLt hq
  have hX' : p479_X m d u v = p479_X m d' u' v' := Fin.ext hX
  have hY' : p479_Y m d u v = p479_Y m d' u' v' := Fin.ext hY
  rw [hX', hY'] at hr
  have hdd : d = d' := p479_dig_inj m d d' _ hr
  subst hdd
  refine ⟨rfl, ?_⟩
  rcases p479_fin3 d with rfl | rfl | rfl
  · have a1 : u + v + 1 = u' + v' + 1 := hX'
    have a2 : u = u' := hY'
    subst a2
    exact ⟨rfl, add_left_cancel (add_right_cancel a1)⟩
  · have a1 : u = u' := hX'
    have a2 : u + v = u' + v' := hY'
    subst a1
    exact ⟨rfl, add_left_cancel a2⟩
  · exact ⟨hX', hY'⟩

theorem p479_tab_lt (m : ℕ) (d : Fin 3) (u v : Fin (m + 2)) : p479_tab m d u v < 3 * (m + 2) ^ 2 := by
  unfold p479_tab
  have hd := p479_dig_le m d (p479_X m d u v + p479_Y m d u v)
  have hx := (p479_X m d u v).isLt
  have hy := (p479_Y m d u v).isLt
  have h1 : (m + 2) * (p479_X m d u v).val ≤ (m + 2) * (m + 1) := Nat.mul_le_mul_left (m + 2) (by omega)
  have h2 : (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 2) := by ring
  omega

theorem p479_split (m : ℕ) (g1 g2 g3 : Fin (m + 2) → ℕ) :
    ∑ x : Fin (m + 2), (3 * ((m + 2) * g1 x + g2 x) + g3 x)
      = 3 * ((m + 2) * (∑ x : Fin (m + 2), g1 x) + ∑ x : Fin (m + 2), g2 x) + ∑ x : Fin (m + 2), g3 x := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem p479_tab2 (m : ℕ) (u v : Fin (m + 2)) :
    p479_tab m 2 u v = 3 * ((m + 2) * u.val + v.val) + p479_dig m 2 (u + v) := rfl

theorem p479_tab1 (m : ℕ) (u v : Fin (m + 2)) :
    p479_tab m 1 u v = 3 * ((m + 2) * u.val + (u + v).val) + p479_dig m 1 (u + (u + v)) := rfl

theorem p479_tab0 (m : ℕ) (u v : Fin (m + 2)) :
    p479_tab m 0 u v = 3 * ((m + 2) * (u + v + 1).val + u.val) + p479_dig m 0 (u + v + 1 + u) := rfl

theorem p479_h1 (m : ℕ) (i : Fin (m + 2)) :
    ∑ k : Fin (m + 2), p479_tab m 1 i k = ∑ j : Fin (m + 2), p479_tab m 2 i j := by
  have e : ∑ k : Fin (m + 2), p479_tab m 1 i k
      = ∑ y : Fin (m + 2), (3 * ((m + 2) * i.val + y.val) + p479_dig m 1 (i + y)) :=
    Equiv.sum_comp (Equiv.addLeft i) (fun y : Fin (m + 2) => 3 * ((m + 2) * i.val + y.val) + p479_dig m 1 (i + y))
  rw [e]
  simp only [p479_tab2]
  rw [p479_split, p479_split, p479_dig_suml, p479_dig_suml]

theorem p479_h2 (m : ℕ) (j : Fin (m + 2)) :
    ∑ k : Fin (m + 2), p479_tab m 0 j k = ∑ i : Fin (m + 2), p479_tab m 2 i j := by
  have e : ∑ k : Fin (m + 2), p479_tab m 0 j k
      = ∑ x : Fin (m + 2), (3 * ((m + 2) * x.val + j.val) + p479_dig m 0 (x + j)) :=
    Equiv.sum_comp ((Equiv.addLeft j).trans (Equiv.addRight (1 : Fin (m + 2))))
      (fun x : Fin (m + 2) => 3 * ((m + 2) * x.val + j.val) + p479_dig m 0 (x + j))
  rw [e]
  simp only [p479_tab2]
  rw [p479_split, p479_split, p479_dig_sumr, p479_dig_sumr]

theorem p479_h3 (m : ℕ) (k : Fin (m + 2)) :
    ∑ j : Fin (m + 2), p479_tab m 0 j k = ∑ i : Fin (m + 2), p479_tab m 1 i k := by
  have e1 : ∑ j : Fin (m + 2), (j + k + 1).val = ∑ x : Fin (m + 2), x.val :=
    Equiv.sum_comp ((Equiv.addRight k).trans (Equiv.addRight (1 : Fin (m + 2)))) (fun x : Fin (m + 2) => x.val)
  have e2 : ∑ i : Fin (m + 2), (i + k).val = ∑ x : Fin (m + 2), x.val :=
    Equiv.sum_comp (Equiv.addRight k) (fun x : Fin (m + 2) => x.val)
  have e3 : ∑ j : Fin (m + 2), p479_dig m 0 (j + k + 1 + j) = ∑ i : Fin (m + 2), p479_dig m 1 (i + (i + k)) := by
    have e4 : ∑ j : Fin (m + 2), p479_dig m 1 ((j + 1) + ((j + 1) + k))
        = ∑ i : Fin (m + 2), p479_dig m 1 (i + (i + k)) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 2))) (fun i : Fin (m + 2) => p479_dig m 1 (i + (i + k)))
    rw [← e4]
    apply Finset.sum_congr rfl
    intro j _
    have e5 : j + 1 + (j + 1 + k) = (j + k + 1 + j) + 1 := by abel
    rw [e5]
    rfl
  simp only [p479_tab0, p479_tab1]
  rw [p479_split, p479_split, e1, e2, e3]

def p479_cube (m : ℕ) : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℤ :=
  p479_fill (m + 2) 0 (fun i j => (p479_tab m 2 i j : ℤ)) (fun i k => (p479_tab m 1 i k : ℤ))
    (fun j k => (p479_tab m 0 j k : ℤ))

theorem p479_line (m : ℕ) (d : Fin 3) (u v : Fin (m + 2)) :
    OMA.S_mo_162476.lineSumN (m + 2) (p479_cube m) (d, u, v) = (p479_tab m d u v : ℤ) := by
  have h1 : ∀ i : Fin (m + 2), ∑ k : Fin (m + 2), (p479_tab m 1 i k : ℤ)
      = ∑ j : Fin (m + 2), (p479_tab m 2 i j : ℤ) := by
    intro i
    rw [← Nat.cast_sum, ← Nat.cast_sum, p479_h1]
  have h2 : ∀ j : Fin (m + 2), ∑ k : Fin (m + 2), (p479_tab m 0 j k : ℤ)
      = ∑ i : Fin (m + 2), (p479_tab m 2 i j : ℤ) := by
    intro j
    rw [← Nat.cast_sum, ← Nat.cast_sum, p479_h2]
  have h3 : ∀ k : Fin (m + 2), ∑ j : Fin (m + 2), (p479_tab m 0 j k : ℤ)
      = ∑ i : Fin (m + 2), (p479_tab m 1 i k : ℤ) := by
    intro k
    rw [← Nat.cast_sum, ← Nat.cast_sum, p479_h3]
  rcases p479_fin3 d with rfl | rfl | rfl
  · have e : OMA.S_mo_162476.lineSumN (m + 2) (p479_cube m) (0, u, v)
        = ∑ t : Fin (m + 2), p479_cube m t u v := rfl
    rw [e]
    unfold p479_cube
    exact p479_fill1 (m + 2) 0 (fun i j => (p479_tab m 2 i j : ℤ)) (fun i k => (p479_tab m 1 i k : ℤ))
      (fun j k => (p479_tab m 0 j k : ℤ)) u v
  · have e : OMA.S_mo_162476.lineSumN (m + 2) (p479_cube m) (1, u, v)
        = ∑ t : Fin (m + 2), p479_cube m u t v := rfl
    rw [e]
    unfold p479_cube
    exact p479_fill2 (m + 2) 0 (fun i j => (p479_tab m 2 i j : ℤ)) (fun i k => (p479_tab m 1 i k : ℤ))
      (fun j k => (p479_tab m 0 j k : ℤ)) h3 u v
  · have e : OMA.S_mo_162476.lineSumN (m + 2) (p479_cube m) (2, u, v)
        = ∑ t : Fin (m + 2), p479_cube m u v t := rfl
    rw [e]
    unfold p479_cube
    exact p479_fill3 (m + 2) 0 (fun i j => (p479_tab m 2 i j : ℤ)) (fun i k => (p479_tab m 1 i k : ℤ))
      (fun j k => (p479_tab m 0 j k : ℤ)) h1 h2 u v

theorem p479_exists (m : ℕ) : ∃ c : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℤ,
    Function.Injective (OMA.S_mo_162476.lineSumN (m + 2) c) ∧
      Finset.univ.image (OMA.S_mo_162476.lineSumN (m + 2) c)
        = Finset.Icc (0 : ℤ) (3 * ((m + 2 : ℕ) : ℤ) ^ 2 - 1) := by
  refine ⟨p479_cube m, ?_⟩
  have hinj : Function.Injective (OMA.S_mo_162476.lineSumN (m + 2) (p479_cube m)) := by
    rintro ⟨d, u, v⟩ ⟨d', u', v'⟩ h
    rw [p479_line, p479_line] at h
    obtain ⟨h1, h2, h3⟩ := p479_tab_inj m d d' u v u' v' (Nat.cast_injective h)
    rw [h1, h2, h3]
  refine ⟨hinj, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨⟨d, u, v⟩, -, rfl⟩ := Finset.mem_image.mp hx
    rw [p479_line, Finset.mem_Icc]
    have hlt := p479_tab_lt m d u v
    have hz : ((p479_tab m d u v : ℕ) : ℤ) < ((3 * (m + 2) ^ 2 : ℕ) : ℤ) := Nat.cast_lt.mpr hlt
    rw [Nat.cast_mul, Nat.cast_pow] at hz
    constructor
    · exact Int.natCast_nonneg _
    · have hc : ((3 : ℕ) : ℤ) = 3 := rfl
      rw [hc] at hz
      omega
  · rw [Finset.card_image_of_injective _ hinj, Int.card_Icc, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have e : (3 * ((m + 2 : ℕ) : ℤ) ^ 2 - 1 + 1 - 0) = ((3 * ((m + 2) * (m + 2)) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, Int.toNat_natCast]

theorem p479_one : ¬ ∃ c : Fin 1 → Fin 1 → Fin 1 → ℤ, Function.Injective (OMA.S_mo_162476.lineSumN 1 c) := by
  rintro ⟨c, hc⟩
  have h : OMA.S_mo_162476.lineSumN 1 c (0, 0, 0) = OMA.S_mo_162476.lineSumN 1 c (1, 0, 0) := by
    show (∑ t : Fin 1, if (0 : Fin 3) = 0 then c t 0 0 else if (0 : Fin 3) = 1 then c 0 t 0 else c 0 0 t)
      = ∑ t : Fin 1, if (1 : Fin 3) = 0 then c t 0 0 else if (1 : Fin 3) = 1 then c 0 t 0 else c 0 0 t
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  have h2 := congrArg Prod.fst (hc h)
  exact absurd h2 (by decide)

theorem p479_two : Function.Injective OMA.S_mo_162476.lineSum ∧
    Finset.univ.image OMA.S_mo_162476.lineSum = Finset.Icc (0 : ℤ) 11 := by
  constructor
  · decide +kernel
  · decide +kernel

end Mo162476Corrected

open OMA.S_mo_162476 Mo162476Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_162476.main := by
  refine ⟨p479_two, ?_, p479_one⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact p479_exists m
