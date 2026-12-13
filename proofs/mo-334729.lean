import OMAStatements.S_mo_334729

import Mathlib

/-!
# MathOverflow 334729: the number of pairs of m × m matrices over F_q with zero product

Card{(A, B) | A B = 0} = ∑_k q^(m(m-k)) · binom(m,k)_q² · |GL_k(F_q)|. Count B for a fixed A (columns of B in the kernel of A),
and count A by the dimension of its row span, with a recursion on the number of rows.
-/

namespace MO334729Corrected
open OMA.S_mo_334729

def p69g (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => p69g q m k + q ^ (k + 1) * p69g q m (k + 1)

theorem p69g_spec (q m k : ℕ) :
    (p69g q m k : ℤ) * ∏ i ∈ Finset.range k, ((q : ℤ) ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range k, ((q : ℤ) ^ (m - i) - 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [p69g]
    | succ k =>
      simp only [p69g, Nat.cast_zero, zero_mul]
      symm
      exact Finset.prod_eq_zero (i := 0) (by simp) (by simp)
  | succ m ih =>
    cases k with
    | zero => simp [p69g]
    | succ k =>
      have h1 : ∏ i ∈ Finset.range (k + 1), ((q : ℤ) ^ (m + 1 - i) - 1) =
          ((q : ℤ) ^ (m + 1) - 1) * ∏ i ∈ Finset.range k, ((q : ℤ) ^ (m - i) - 1) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp
      have h2 := ih k
      have h3 := ih (k + 1)
      simp only [Finset.prod_range_succ] at h3
      simp only [p69g, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h1, Finset.prod_range_succ]
      rcases le_or_gt k m with hkm | hkm
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
        simp only [Nat.add_sub_cancel_left] at h3
        linear_combination ((q : ℤ) ^ (k + 1) - 1) * h2 + (q : ℤ) ^ (k + 1) * h3
      · have hG : ∏ i ∈ Finset.range k, ((q : ℤ) ^ (m - i) - 1) = 0 :=
          Finset.prod_eq_zero (i := m) (Finset.mem_range.2 hkm) (by simp)
        rw [hG] at h2 h3 ⊢
        linear_combination ((q : ℤ) ^ (k + 1) - 1) * h2 + (q : ℤ) ^ (k + 1) * h3

theorem p69_qbinom (q m k : ℕ) (hq : 2 ≤ q) : qbinom q m k = p69g q m k := by
  have hc : ∀ j, (((q ^ j - 1 : ℕ)) : ℤ) = (q : ℤ) ^ j - 1 := fun j => by
    have : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    push_cast [this]
    ring
  have hD : 0 < ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := Finset.prod_pos (fun i _ =>
    Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) (by omega)))
  have hE : ∏ i ∈ Finset.range k, (q ^ (m - i) - 1) =
      p69g q m k * ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by
    rw [← Nat.cast_inj (R := ℤ)]
    simp only [Nat.cast_prod, Nat.cast_mul, hc]
    exact (p69g_spec q m k).symm
  unfold qbinom
  rw [hE, Nat.mul_div_cancel _ hD]

def p69Q (q : ℤ) (k x : ℕ) : ℤ := ∏ i ∈ Finset.range k, (q ^ x - q ^ i)

theorem p69Q_succ (q : ℤ) (k x : ℕ) : p69Q q (k + 1) x = p69Q q k x * (q ^ x - q ^ k) :=
  Finset.prod_range_succ _ _

theorem p69Q_succ_succ (q : ℤ) (k n : ℕ) :
    p69Q q (k + 1) (n + 1) = (q ^ (n + 1) - 1) * q ^ k * p69Q q k n := by
  unfold p69Q
  rw [Finset.prod_range_succ']
  have : ∀ i ∈ Finset.range k, q ^ (n + 1) - q ^ (i + 1) = q * (q ^ n - q ^ i) := by
    intros; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

theorem p69Q_zero (q : ℤ) (k : ℕ) : p69Q q (k + 1) 0 = 0 :=
  Finset.prod_eq_zero (i := 0) (by simp) (by simp)

section count

variable (F : Type) [Field F]

noncomputable def p69dim {m n : ℕ} (v : Fin n → Fin m → F) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range v))

open Classical in
theorem p69dim_cons {m n : ℕ} (x : Fin m → F) (v : Fin n → Fin m → F) :
    p69dim F (Fin.cons x v : Fin (n + 1) → Fin m → F) =
      if x ∈ Submodule.span F (Set.range v) then p69dim F v else p69dim F v + 1 := by
  unfold p69dim
  rw [Fin.range_cons]
  split_ifs with hx
  · rw [Submodule.span_insert_eq_span hx]
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ Submodule.zero_mem _)
    rw [Submodule.span_insert]
    have hd : Disjoint (Submodule.span F (Set.range v)) (Submodule.span F {x}) :=
      (Submodule.disjoint_span_singleton' hx0).2 hx
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {x})
      (Submodule.span F (Set.range v))
    rw [hd.symm.eq_bot, finrank_bot, finrank_span_singleton hx0] at h1
    omega

open Classical in
theorem p69_inner [Fintype F] (m : ℕ) (W : Submodule F (Fin m → F)) (a b : ℤ) :
    ∑ x : Fin m → F, (if x ∈ W then a else b) =
      (Fintype.card F : ℤ) ^ (Module.finrank F W) * a +
        ((Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ (Module.finrank F W)) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hW : ((Finset.univ.filter (fun x : Fin m → F => x ∈ W)).card : ℤ) =
      (Fintype.card F : ℤ) ^ (Module.finrank F W) := by
    have := Module.natCard_eq_pow_finrank (K := F) (V := W)
    rw [Nat.card_eq_fintype_card (α := F)] at this
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact_mod_cast this
  have hU := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Fin m → F => x ∈ W)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hU
  have hU' : ((Finset.univ.filter (fun x : Fin m → F => ¬ x ∈ W)).card : ℤ) =
      (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ (Module.finrank F W) := by
    rw [← hW]
    have := congrArg (fun t : ℕ => (t : ℤ)) hU
    push_cast at this
    linarith
  rw [hW, hU']

open Classical in
noncomputable def p69f [Fintype F] (m n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n → Fin m → F => p69dim F v = k)).card

open Classical in
theorem p69f_rec [Fintype F] (m n j : ℕ) :
    (p69f F m (n + 1) j : ℤ) = ∑ v : Fin n → Fin m → F,
      ((if p69dim F v = j then (Fintype.card F : ℤ) ^ (p69dim F v) else 0) +
        (if p69dim F v + 1 = j then
          (Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ (p69dim F v) else 0)) := by
  unfold p69f
  rw [Finset.card_filter]
  push_cast
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin m → F)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have e : ∀ x : Fin m → F,
      (if p69dim F ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin m → F)) (x, v)) = j
        then (1 : ℤ) else 0) =
      if x ∈ Submodule.span F (Set.range v) then (if p69dim F v = j then 1 else 0)
        else (if p69dim F v + 1 = j then 1 else 0) := by
    intro x
    have := p69dim_cons F x v
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, this]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => e x), p69_inner]
  have hd : Module.finrank F (Submodule.span F (Set.range v)) = p69dim F v := rfl
  rw [hd]
  split_ifs <;> simp_all

theorem p69f_succ_succ [Fintype F] (m n k : ℕ) :
    (p69f F m (n + 1) (k + 1) : ℤ) = (Fintype.card F : ℤ) ^ (k + 1) * p69f F m n (k + 1) +
      ((Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ k) * p69f F m n k := by
  classical
  rw [p69f_rec]
  unfold p69f
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs <;> simp_all

theorem p69f_succ_zero [Fintype F] (m n : ℕ) :
    (p69f F m (n + 1) 0 : ℤ) = p69f F m n 0 := by
  classical
  rw [p69f_rec]
  unfold p69f
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs <;> simp_all

theorem p69f_zero [Fintype F] (m k : ℕ) : p69f F m 0 k = if k = 0 then 1 else 0 := by
  classical
  have h : ∀ v : Fin 0 → Fin m → F, p69dim F v = 0 := by
    intro v
    simp [p69dim, Set.range_eq_empty]
  unfold p69f
  simp only [h]
  split_ifs with hk
  · subst hk
    simp
  · simp [Ne.symm hk]

theorem p69_closed [Fintype F] (m n k : ℕ) :
    (p69f F m n k : ℤ) * p69Q (Fintype.card F) k k =
      p69Q (Fintype.card F) k m * p69Q (Fintype.card F) k n := by
  induction n generalizing k with
  | zero =>
    rw [p69f_zero]
    cases k with
    | zero => simp [p69Q]
    | succ k => simp [p69Q_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [p69f_succ_zero]
      exact ih 0
    | succ k =>
      have ih1 := ih (k + 1)
      have ih0 := ih k
      rw [p69f_succ_succ]
      rw [p69Q_succ_succ _ k k, p69Q_succ _ k m, p69Q_succ _ k n] at ih1
      rw [p69Q_succ_succ _ k k, p69Q_succ _ k m, p69Q_succ_succ _ k n]
      linear_combination (Fintype.card F : ℤ) ^ (k + 1) * ih1 +
        ((Fintype.card F : ℤ) ^ m - (Fintype.card F : ℤ) ^ k) *
          ((Fintype.card F : ℤ) ^ (k + 1) - 1) * (Fintype.card F : ℤ) ^ k * ih0

theorem p69Q_split (q : ℤ) (k m : ℕ) (hk : k ≤ m) :
    p69Q q k m = (∏ i ∈ Finset.range k, q ^ i) * ∏ i ∈ Finset.range k, (q ^ (m - i) - 1) := by
  unfold p69Q
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have : q ^ m = q ^ i * q ^ (m - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [this]
  ring

theorem p69_reflect (q : ℤ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) = ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := by
  rw [← Finset.prod_range_reflect (fun i => q ^ (i + 1) - 1) k]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have : k - 1 - i + 1 = k - i := by omega
  simp only [this]

theorem p69_rank_count [Fintype F] (m k : ℕ) (hk : k ≤ m) :
    p69f F m m k = qbinom (Fintype.card F) m k ^ 2 * glOrder (Fintype.card F) k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F with hqdef
  have hc := p69_closed F m m k
  rw [← hqdef] at hc
  rw [p69Q_split _ k m hk, p69Q_split _ k k le_rfl, p69_reflect, ← p69g_spec q m k] at hc
  have hgl : (glOrder q k : ℤ) = p69Q q k k := by
    unfold glOrder p69Q
    push_cast
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    have : q ^ j ≤ q ^ k := Nat.pow_le_pow_right (by omega) hj'.le
    push_cast [this]
    ring
  rw [p69Q_split _ k k le_rfl, p69_reflect] at hgl
  have hE : (∏ i ∈ Finset.range k, (q : ℤ) ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0)))
  have hD : (∏ i ∈ Finset.range k, ((q : ℤ) ^ (i + 1) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 (fun i _ => ?_)
    have : (1 : ℤ) < (q : ℤ) ^ (i + 1) :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (Nat.succ_ne_zero i)
    linarith
  rw [p69_qbinom q m k hq, ← Nat.cast_inj (R := ℤ)]
  push_cast
  rw [hgl]
  apply mul_right_cancel₀ (mul_ne_zero hE hD)
  linear_combination hc

noncomputable def p69dm {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : ℕ := p69dim F A

theorem p69_count_B [Fintype F] (m : ℕ) (A : Matrix (Fin m) (Fin m) F) :
    Nat.card {B : Matrix (Fin m) (Fin m) F // A * B = 0} =
      Fintype.card F ^ (m * (m - p69dm F A)) := by
  let e : {B : Matrix (Fin m) (Fin m) F // A * B = 0} ≃ (Fin m → LinearMap.ker A.mulVecLin) :=
    { toFun := fun B j => ⟨fun i => B.1 i j, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        have := congrFun (congrFun B.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun c => ⟨fun i j => (c j).1 i, by
        ext i j
        have := congrFun (LinearMap.mem_ker.1 (c j).2) i
        show (∑ x, A i x * (c j).1 x) = 0
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] using this⟩
      left_inv := fun B => Subtype.ext rfl
      right_inv := fun c => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_fun, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    ← pow_mul]
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : p69dm F A = Module.finrank F (LinearMap.range A.mulVecLin) := by
    rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row]
    rfl
  rw [h2]
  congr 1
  rw [mul_comm]
  congr 1
  omega

theorem p69_dim_le [Fintype F] (m n : ℕ) (v : Fin n → Fin m → F) : p69dim F v ≤ m := by
  have := Submodule.finrank_le (Submodule.span F (Set.range v))
  rw [Module.finrank_fin_fun] at this
  exact this

end count

end MO334729Corrected

open OMA.S_mo_334729 MO334729Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_334729.main := by
  intro F _ _ m
  let _ := Fintype.ofFinite F
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun A B : Matrix (Fin m) (Fin m) F => A * B = 0)), Nat.card_sigma]
  simp only [p69_count_B, Nat.card_eq_fintype_card (α := F)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Matrix (Fin m) (Fin m) F => p69dm F A)
    (t := Finset.range (m + 1)) (fun A _ => Finset.mem_range.2 (Nat.lt_succ_of_le (p69_dim_le F m m A)))]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.1 hA).2]), Finset.sum_const,
    smul_eq_mul]
  have h' : (Finset.univ.filter (fun A : Matrix (Fin m) (Fin m) F => p69dm F A = k)).card =
      p69f F m m k := rfl
  rw [h', p69_rank_count F m k hk']
  ring
