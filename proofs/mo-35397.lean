import OMAStatements.S_mo_35397

import Mathlib

/-!
# mo-35397: derived subgroup of an unrestricted product, and perfect groups with a non-perfect product

First part: closure induction one way, induction on the number of commutators the other way. Second part: for
each k a group of block upper triangular matrices [[1,a,c],[0,P_s,b],[0,0,1]] over ZMod 3 (s an even permutation
of 5 points, rows of a and columns of b of sum zero). It is perfect, its centre contains all 3^(k^2) matrices c,
and a commutator depends only on (s,a,b), so products of c commutators are too few for k = 20c+10.
-/

namespace Mo35397Corrected
open OMA.S_mo_35397
open scoped Pointwise commutatorElement

-- MODULE 0: the groups H_k (tuples (s, a, b, c), block upper triangular law)
open scoped commutatorElement

theorem p539_inv_app (s : Equiv.Perm (Fin 5)) (x : Fin 5) : s⁻¹ (s x) = x := s.symm_apply_apply x

theorem p539_app_inv (s : Equiv.Perm (Fin 5)) (x : Fin 5) : s (s⁻¹ x) = x := s.apply_symm_apply x

structure p539_H (k : ℕ) where
  s : Equiv.Perm (Fin 5)
  a : Fin k → Fin 5 → ZMod 3
  b : Fin 5 → Fin k → ZMod 3
  c : Fin k → Fin k → ZMod 3

theorem p539_ext {k : ℕ} (g h : p539_H k) (hs : g.s = h.s) (ha : g.a = h.a) (hb : g.b = h.b)
    (hc : g.c = h.c) : g = h := by
  obtain ⟨s, a, b, c⟩ := g
  obtain ⟨s', a', b', c'⟩ := h
  dsimp only at hs ha hb hc
  subst hs ha hb hc
  rfl

def p539_mul {k : ℕ} (g h : p539_H k) : p539_H k :=
  ⟨g.s * h.s, fun i x => h.a i x + g.a i (h.s x), fun x j => g.b x j + h.b (g.s⁻¹ x) j,
    fun i j => g.c i j + h.c i j + ∑ x : Fin 5, g.a i x * h.b x j⟩

def p539_one (k : ℕ) : p539_H k := ⟨1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

def p539_inv {k : ℕ} (g : p539_H k) : p539_H k :=
  ⟨g.s⁻¹, fun i x => -g.a i (g.s⁻¹ x), fun x j => -g.b (g.s x) j,
    fun i j => -g.c i j + ∑ x : Fin 5, g.a i (g.s⁻¹ x) * g.b x j⟩

theorem p539_assoc {k : ℕ} (g h f : p539_H k) :
    p539_mul (p539_mul g h) f = p539_mul g (p539_mul h f) := by
  apply p539_ext
  · exact mul_assoc g.s h.s f.s
  · funext i x
    simp only [p539_mul, Equiv.Perm.mul_apply]
    ring
  · funext x j
    simp only [p539_mul, Equiv.Perm.mul_apply, mul_inv_rev]
    ring
  · funext i j
    have key := Equiv.sum_comp h.s (fun x => g.a i x * f.b (h.s⁻¹ x) j)
    simp only [p539_inv_app] at key
    simp only [p539_mul, add_mul, mul_add, Finset.sum_add_distrib]
    rw [← key]
    ring

theorem p539_one_mul' {k : ℕ} (g : p539_H k) : p539_mul (p539_one k) g = g := by
  apply p539_ext
  · exact one_mul g.s
  · funext i x
    simp only [p539_mul, p539_one, add_zero]
  · funext x j
    simp only [p539_mul, p539_one, zero_add, inv_one, Equiv.Perm.one_apply]
  · funext i j
    simp only [p539_mul, p539_one, zero_add, zero_mul, Finset.sum_const_zero, add_zero]

theorem p539_mul_one' {k : ℕ} (g : p539_H k) : p539_mul g (p539_one k) = g := by
  apply p539_ext
  · exact mul_one g.s
  · funext i x
    simp only [p539_mul, p539_one, zero_add, Equiv.Perm.one_apply]
  · funext x j
    simp only [p539_mul, p539_one, add_zero]
  · funext i j
    simp only [p539_mul, p539_one, mul_zero, Finset.sum_const_zero, add_zero]

theorem p539_inv_mul' {k : ℕ} (g : p539_H k) : p539_mul (p539_inv g) g = p539_one k := by
  apply p539_ext
  · exact inv_mul_cancel g.s
  · funext i x
    simp only [p539_mul, p539_inv, p539_one, p539_inv_app, add_neg_cancel]
  · funext x j
    simp only [p539_mul, p539_inv, p539_one, inv_inv, neg_add_cancel]
  · funext i j
    simp only [p539_mul, p539_inv, p539_one, neg_mul, Finset.sum_neg_distrib]
    ring

instance p539_instGroup (k : ℕ) : Group (p539_H k) where
  mul := p539_mul
  one := p539_one k
  inv := p539_inv
  mul_assoc := p539_assoc
  one_mul := p539_one_mul'
  mul_one := p539_mul_one'
  inv_mul_cancel := p539_inv_mul'

theorem p539_mul_s {k : ℕ} (g h : p539_H k) : (g * h).s = g.s * h.s := rfl
theorem p539_mul_a {k : ℕ} (g h : p539_H k) :
    (g * h).a = fun i x => h.a i x + g.a i (h.s x) := rfl
theorem p539_mul_b {k : ℕ} (g h : p539_H k) :
    (g * h).b = fun x j => g.b x j + h.b (g.s⁻¹ x) j := rfl
theorem p539_mul_c {k : ℕ} (g h : p539_H k) :
    (g * h).c = fun i j => g.c i j + h.c i j + ∑ x : Fin 5, g.a i x * h.b x j := rfl
theorem p539_one_s (k : ℕ) : (1 : p539_H k).s = 1 := rfl
theorem p539_one_a (k : ℕ) : (1 : p539_H k).a = fun _ _ => 0 := rfl
theorem p539_one_b (k : ℕ) : (1 : p539_H k).b = fun _ _ => 0 := rfl
theorem p539_one_c (k : ℕ) : (1 : p539_H k).c = fun _ _ => 0 := rfl
theorem p539_inv_s {k : ℕ} (g : p539_H k) : (g⁻¹).s = g.s⁻¹ := rfl
theorem p539_inv_a {k : ℕ} (g : p539_H k) : (g⁻¹).a = fun i x => -g.a i (g.s⁻¹ x) := rfl
theorem p539_inv_b {k : ℕ} (g : p539_H k) : (g⁻¹).b = fun x j => -g.b (g.s x) j := rfl

-- MODULE 1: the first conjunct (the present main) and two general lemmas on powers of the commutator set
theorem p539_map_pow {G G' : Type*} [Group G] [Group G'] (f : G →* G') (c : ℕ) :
    ∀ y : G, y ∈ (commutatorSet G) ^ c → f y ∈ (commutatorSet G') ^ c := by
  induction c with
  | zero =>
    intro y hy
    rw [pow_zero, Set.mem_one] at hy ⊢
    rw [hy, map_one]
  | succ c ih =>
    intro y hy
    rw [pow_succ] at hy ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hy
    rw [map_mul]
    refine Set.mul_mem_mul (ih u hu) ?_
    obtain ⟨p, q, rfl⟩ := mem_commutatorSet_iff.mp hv
    rw [map_commutatorElement]
    exact mem_commutatorSet_iff.mpr ⟨f p, f q, rfl⟩

theorem p539_inv_pow {G : Type*} [Group G] (c : ℕ) :
    ∀ y : G, y ∈ (commutatorSet G) ^ c → y⁻¹ ∈ (commutatorSet G) ^ c := by
  induction c with
  | zero =>
    intro y hy
    rw [pow_zero, Set.mem_one] at hy ⊢
    rw [hy, inv_one]
  | succ c ih =>
    intro y hy
    rw [pow_succ] at hy
    rw [pow_succ']
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hy
    rw [mul_inv_rev]
    refine Set.mul_mem_mul ?_ (ih u hu)
    obtain ⟨p, q, rfl⟩ := mem_commutatorSet_iff.mp hv
    rw [commutatorElement_inv]
    exact mem_commutatorSet_iff.mpr ⟨q, p, rfl⟩

theorem p539_main1 : ∀ {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    (x : (i : ι) → G i),
    x ∈ commutator ((i : ι) → G i) ↔
      ∃ c : ℕ, ∀ i, x i ∈ (commutatorSet (G i)) ^ c := by
  intro ι G _ x
  constructor
  · intro hx
    have h1 : ∃ c : ℕ, x ∈ (commutatorSet ((i : ι) → G i)) ^ c := by
      rw [commutator_eq_closure] at hx
      induction hx using Subgroup.closure_induction with
      | mem y hy => exact ⟨1, by rw [pow_one]; exact hy⟩
      | one => exact ⟨0, by rw [pow_zero]; exact Set.mem_one.mpr rfl⟩
      | mul y z _ _ hy hz =>
        obtain ⟨c, hc⟩ := hy
        obtain ⟨d, hd⟩ := hz
        exact ⟨c + d, by rw [pow_add]; exact Set.mul_mem_mul hc hd⟩
      | inv y _ hy =>
        obtain ⟨c, hc⟩ := hy
        exact ⟨c, p539_inv_pow c y hc⟩
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, fun i => p539_map_pow (Pi.evalMonoidHom G i) c x hc⟩
  · rintro ⟨c, hc⟩
    induction c generalizing x with
    | zero =>
      have hx1 : x = 1 := by
        funext i
        have hi := hc i
        rw [pow_zero, Set.mem_one] at hi
        exact hi
      rw [hx1]
      exact Subgroup.one_mem _
    | succ c ih =>
      have h2 : ∀ i, ∃ u v : G i, u ∈ (commutatorSet (G i)) ^ c ∧ v ∈ commutatorSet (G i) ∧
          u * v = x i := by
        intro i
        have hi := hc i
        rw [pow_succ] at hi
        obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hi
        exact ⟨u, v, hu, hv, huv⟩
      choose u v hu hv huv using h2
      have h3 : ∀ i, ∃ p q : G i, ⁅p, q⁆ = v i := fun i => mem_commutatorSet_iff.mp (hv i)
      choose p q hpq using h3
      have hx : x = u * ⁅p, q⁆ := by
        funext i
        show x i = u i * ⁅p i, q i⁆
        rw [← huv i, ← hpq i]
      rw [hx]
      refine Subgroup.mul_mem _ (ih u hu) ?_
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure (mem_commutatorSet_iff.mpr ⟨p, q, rfl⟩)

-- MODULE 2: special elements, the subgroup G_k and its perfectness
def p539_zc (k : ℕ) (C : Fin k → Fin k → ZMod 3) : p539_H k := ⟨1, fun _ _ => 0, fun _ _ => 0, C⟩
def p539_ua (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) : p539_H k := ⟨1, A, fun _ _ => 0, fun _ _ => 0⟩
def p539_ub (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) : p539_H k := ⟨1, fun _ _ => 0, B, fun _ _ => 0⟩
def p539_tf (k : ℕ) (s : Equiv.Perm (Fin 5)) : p539_H k := ⟨s, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

theorem p539_zc_s (k : ℕ) (C : Fin k → Fin k → ZMod 3) : (p539_zc k C).s = 1 := rfl
theorem p539_zc_a (k : ℕ) (C : Fin k → Fin k → ZMod 3) : (p539_zc k C).a = fun _ _ => 0 := rfl
theorem p539_zc_b (k : ℕ) (C : Fin k → Fin k → ZMod 3) : (p539_zc k C).b = fun _ _ => 0 := rfl
theorem p539_zc_c (k : ℕ) (C : Fin k → Fin k → ZMod 3) : (p539_zc k C).c = C := rfl
theorem p539_ua_s (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) : (p539_ua k A).s = 1 := rfl
theorem p539_ua_a (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) : (p539_ua k A).a = A := rfl
theorem p539_ua_b (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) : (p539_ua k A).b = fun _ _ => 0 := rfl
theorem p539_ua_c (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) : (p539_ua k A).c = fun _ _ => 0 := rfl
theorem p539_ub_s (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) : (p539_ub k B).s = 1 := rfl
theorem p539_ub_a (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) : (p539_ub k B).a = fun _ _ => 0 := rfl
theorem p539_ub_b (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) : (p539_ub k B).b = B := rfl
theorem p539_ub_c (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) : (p539_ub k B).c = fun _ _ => 0 := rfl
theorem p539_tf_s (k : ℕ) (s : Equiv.Perm (Fin 5)) : (p539_tf k s).s = s := rfl
theorem p539_tf_a (k : ℕ) (s : Equiv.Perm (Fin 5)) : (p539_tf k s).a = fun _ _ => 0 := rfl
theorem p539_tf_b (k : ℕ) (s : Equiv.Perm (Fin 5)) : (p539_tf k s).b = fun _ _ => 0 := rfl
theorem p539_tf_c (k : ℕ) (s : Equiv.Perm (Fin 5)) : (p539_tf k s).c = fun _ _ => 0 := rfl

theorem p539_tf_mul (k : ℕ) (s t : Equiv.Perm (Fin 5)) :
    p539_tf k (s * t) = p539_tf k s * p539_tf k t := by
  apply p539_ext
  · rfl
  · funext i x
    simp only [p539_mul_a, p539_tf_a, add_zero]
  · funext x j
    simp only [p539_mul_b, p539_tf_b, add_zero]
  · funext i j
    simp only [p539_mul_c, p539_tf_c, p539_tf_a, add_zero, zero_mul, Finset.sum_const_zero]

def p539_ts (k : ℕ) : Equiv.Perm (Fin 5) →* p539_H k where
  toFun := p539_tf k
  map_one' := rfl
  map_mul' := p539_tf_mul k

theorem p539_ts_apply (k : ℕ) (s : Equiv.Perm (Fin 5)) : p539_ts k s = p539_tf k s := rfl

theorem p539_comm_of_eq {G : Type*} [Group G] (g h w : G) (e : g * h = w * h * g) : ⁅g, h⁆ = w := by
  rw [commutatorElement_def, e]
  group

theorem p539_comm_ua (k : ℕ) (U : Fin k → Fin 5 → ZMod 3) (t : Equiv.Perm (Fin 5)) :
    ⁅p539_ua k U, p539_tf k t⁆ = p539_ua k (fun i x => U i x - U i (t⁻¹ x)) := by
  apply p539_comm_of_eq
  apply p539_ext
  · simp only [p539_mul_s, p539_ua_s, p539_tf_s, one_mul, mul_one]
  · funext i x
    simp only [p539_mul_a, p539_ua_s, p539_ua_a, p539_tf_s, p539_tf_a, 
      Equiv.Perm.one_apply, p539_inv_app, zero_add]
    ring
  · funext x j
    simp only [p539_mul_s, p539_mul_b, p539_ua_s, p539_ua_b, p539_tf_s, p539_tf_b, add_zero]
  · funext i j
    simp only [p539_mul_c, p539_mul_a, p539_ua_c, p539_ua_b, p539_tf_c, p539_tf_b,
      p539_tf_a, add_zero, mul_zero, Finset.sum_const_zero]

theorem p539_comm_ub (k : ℕ) (U : Fin 5 → Fin k → ZMod 3) (t : Equiv.Perm (Fin 5)) :
    ⁅p539_ub k U, p539_tf k t⁆ = p539_ub k (fun x j => U x j - U (t⁻¹ x) j) := by
  apply p539_comm_of_eq
  apply p539_ext
  · simp only [p539_mul_s, p539_ub_s, p539_tf_s, one_mul, mul_one]
  · funext i x
    simp only [p539_mul_a, p539_ub_s, p539_ub_a, p539_tf_s, p539_tf_a, add_zero]
  · funext x j
    simp only [p539_mul_s, p539_mul_b, p539_ub_s, p539_ub_b, p539_tf_s, p539_tf_b, one_mul, 
      inv_one, Equiv.Perm.one_apply, add_zero]
    ring
  · funext i j
    simp only [p539_mul_c, p539_mul_a, p539_ub_c, p539_ub_a, p539_tf_c, p539_tf_b,
      p539_tf_a, add_zero, mul_zero, zero_mul, Finset.sum_const_zero]

theorem p539_comm_ab (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) (B : Fin 5 → Fin k → ZMod 3) :
    ⁅p539_ua k A, p539_ub k B⁆ = p539_zc k (fun i j => ∑ x : Fin 5, A i x * B x j) := by
  apply p539_comm_of_eq
  apply p539_ext
  · simp only [p539_mul_s, p539_ua_s, p539_ub_s, p539_zc_s, one_mul]
  · funext i x
    simp only [p539_mul_a, p539_ua_s, p539_ua_a, p539_ub_s, p539_ub_a, p539_zc_a,
      Equiv.Perm.one_apply, zero_add, add_zero]
  · funext x j
    simp only [p539_mul_s, p539_mul_b, p539_ua_s, p539_ua_b, p539_ub_s, p539_ub_b, p539_zc_s, p539_zc_b,
      one_mul, inv_one, Equiv.Perm.one_apply, zero_add, add_zero]
  · funext i j
    simp only [p539_mul_c, p539_mul_a, p539_ua_c, p539_ua_a, p539_ua_b, p539_ub_c, p539_ub_a,
      p539_ub_b, p539_zc_c, p539_zc_a, add_zero, zero_add, mul_zero, zero_mul,
      Finset.sum_const_zero]

theorem p539_zc_mul (k : ℕ) (C D : Fin k → Fin k → ZMod 3) :
    p539_zc k C * p539_zc k D = p539_zc k (fun i j => C i j + D i j) := by
  apply p539_ext
  · simp only [p539_mul_s, p539_zc_s, one_mul]
  · funext i x
    simp only [p539_mul_a, p539_zc_a, add_zero]
  · funext x j
    simp only [p539_mul_b, p539_zc_b, add_zero]
  · funext i j
    simp only [p539_mul_c, p539_zc_c, p539_zc_a, zero_mul, Finset.sum_const_zero, add_zero]

theorem p539_decomp {k : ℕ} (g : p539_H k) :
    g = p539_zc k (fun i j => g.c i j - ∑ x : Fin 5, g.a i (g.s⁻¹ x) * g.b x j) *
      p539_ua k (fun i x => g.a i (g.s⁻¹ x)) * p539_ub k g.b * p539_tf k g.s := by
  apply p539_ext
  · simp only [p539_mul_s, p539_zc_s, p539_ua_s, p539_ub_s, p539_tf_s, one_mul]
  · funext i x
    simp only [p539_mul_a, p539_zc_a, p539_ua_s, p539_ua_a, p539_ub_s, p539_ub_a, p539_tf_s,
      p539_tf_a, Equiv.Perm.one_apply, p539_inv_app, zero_add, add_zero]
  · funext x j
    simp only [p539_mul_s, p539_mul_b, p539_zc_s, p539_zc_b, p539_ua_s, p539_ua_b, p539_ub_s, p539_ub_b,
      p539_tf_b, one_mul, inv_one, Equiv.Perm.one_apply, zero_add, add_zero]
  · funext i j
    simp only [p539_mul_a, p539_mul_c, p539_zc_a, p539_zc_c,
      p539_ua_s, p539_ua_a, p539_ua_b, p539_ua_c, p539_ub_s, p539_ub_a, p539_ub_b, p539_ub_c,
      p539_tf_b, p539_tf_c, Equiv.Perm.one_apply, zero_add, add_zero,
      mul_zero, Finset.sum_const_zero]
    ring

def p539_G (k : ℕ) : Subgroup (p539_H k) where
  carrier := {g | g.s ∈ alternatingGroup (Fin 5) ∧ (∀ i, ∑ x : Fin 5, g.a i x = 0) ∧
    (∀ j, ∑ x : Fin 5, g.b x j = 0)}
  mul_mem' := by
    intro g h hg hh
    obtain ⟨hg1, hg2, hg3⟩ := hg
    obtain ⟨hh1, hh2, hh3⟩ := hh
    refine ⟨?_, ?_, ?_⟩
    · rw [p539_mul_s]
      exact Subgroup.mul_mem _ hg1 hh1
    · intro i
      simp only [p539_mul_a, Finset.sum_add_distrib]
      rw [hh2 i, Equiv.sum_comp h.s (g.a i), hg2 i, add_zero]
    · intro j
      simp only [p539_mul_b, Finset.sum_add_distrib]
      rw [hg3 j, Equiv.sum_comp (g.s⁻¹) (fun x => h.b x j), hh3 j, add_zero]
  one_mem' := ⟨Subgroup.one_mem _, fun _ => Finset.sum_const_zero, fun _ => Finset.sum_const_zero⟩
  inv_mem' := by
    intro g hg
    obtain ⟨hg1, hg2, hg3⟩ := hg
    refine ⟨?_, ?_, ?_⟩
    · rw [p539_inv_s]
      exact Subgroup.inv_mem _ hg1
    · intro i
      simp only [p539_inv_a, Finset.sum_neg_distrib]
      rw [Equiv.sum_comp (g.s⁻¹) (g.a i), hg2 i, neg_zero]
    · intro j
      simp only [p539_inv_b, Finset.sum_neg_distrib]
      rw [Equiv.sum_comp g.s (fun x => g.b x j), hg3 j, neg_zero]

theorem p539_mem_G {k : ℕ} (g : p539_H k) : g ∈ p539_G k ↔
    g.s ∈ alternatingGroup (Fin 5) ∧ (∀ i, ∑ x : Fin 5, g.a i x = 0) ∧
      (∀ j, ∑ x : Fin 5, g.b x j = 0) := Iff.rfl

def p539_U (r : Fin 5 → ZMod 3) : Fin 5 → ZMod 3 :=
  ![r 1 - r 3 + r 4, r 1 - r 3 + r 4 + r 1, r 1 - r 3 + r 4 + r 1 + r 2,
    r 1 - r 3 + r 4 + r 1 + r 2 + r 3, r 1 - r 3 + r 4 + r 1 + r 2 + r 3 + r 4]

theorem p539_U_0 (r : Fin 5 → ZMod 3) : p539_U r 0 = r 1 - r 3 + r 4 := rfl
theorem p539_U_1 (r : Fin 5 → ZMod 3) : p539_U r 1 = r 1 - r 3 + r 4 + r 1 := rfl
theorem p539_U_2 (r : Fin 5 → ZMod 3) : p539_U r 2 = r 1 - r 3 + r 4 + r 1 + r 2 := rfl
theorem p539_U_3 (r : Fin 5 → ZMod 3) : p539_U r 3 = r 1 - r 3 + r 4 + r 1 + r 2 + r 3 := rfl
theorem p539_U_4 (r : Fin 5 → ZMod 3) :
    p539_U r 4 = r 1 - r 3 + r 4 + r 1 + r 2 + r 3 + r 4 := rfl

theorem p539_three : (3 : ZMod 3) = 0 := by decide

theorem p539_U_sum (r : Fin 5 → ZMod 3) : ∑ x : Fin 5, p539_U r x = 0 := by
  rw [Fin.sum_univ_five, p539_U_0, p539_U_1, p539_U_2, p539_U_3, p539_U_4]
  linear_combination (3 * r 1 + r 2 - r 3 + 2 * r 4) * p539_three

theorem p539_U_eq (r : Fin 5 → ZMod 3) (h : ∑ x : Fin 5, r x = 0) :
    ∀ x : Fin 5, p539_U r x - p539_U r ((finRotate 5)⁻¹ x) = r x := by
  have h0 : (finRotate 5)⁻¹ (0 : Fin 5) = 4 := by decide
  have h1 : (finRotate 5)⁻¹ (1 : Fin 5) = 0 := by decide
  have h2 : (finRotate 5)⁻¹ (2 : Fin 5) = 1 := by decide
  have h3 : (finRotate 5)⁻¹ (3 : Fin 5) = 2 := by decide
  have h4 : (finRotate 5)⁻¹ (4 : Fin 5) = 3 := by decide
  rw [Fin.sum_univ_five] at h
  have hx : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  intro x
  rcases hx x with rfl | rfl | rfl | rfl | rfl
  · rw [h0, p539_U_0, p539_U_4]
    linear_combination (-1 : ZMod 3) * h
  · rw [h1, p539_U_0, p539_U_1]
    ring
  · rw [h2, p539_U_1, p539_U_2]
    ring
  · rw [h3, p539_U_2, p539_U_3]
    ring
  · rw [h4, p539_U_3, p539_U_4]
    ring

theorem p539_rot_mem : finRotate 5 ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
  rfl

theorem p539_tf_mem_G (k : ℕ) (s : Equiv.Perm (Fin 5)) (hs : s ∈ alternatingGroup (Fin 5)) :
    p539_tf k s ∈ p539_G k :=
  (p539_mem_G _).mpr ⟨hs, fun _ => Finset.sum_const_zero, fun _ => Finset.sum_const_zero⟩

theorem p539_ua_mem_G (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) (hA : ∀ i, ∑ x : Fin 5, A i x = 0) :
    p539_ua k A ∈ p539_G k :=
  (p539_mem_G _).mpr ⟨Subgroup.one_mem _, hA, fun _ => Finset.sum_const_zero⟩

theorem p539_ub_mem_G (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) (hB : ∀ j, ∑ x : Fin 5, B x j = 0) :
    p539_ub k B ∈ p539_G k :=
  (p539_mem_G _).mpr ⟨Subgroup.one_mem _, fun _ => Finset.sum_const_zero, hB⟩

theorem p539_zc_mem_G (k : ℕ) (C : Fin k → Fin k → ZMod 3) : p539_zc k C ∈ p539_G k :=
  (p539_mem_G _).mpr ⟨Subgroup.one_mem _, fun _ => Finset.sum_const_zero,
    fun _ => Finset.sum_const_zero⟩

theorem p539_ua_mem (k : ℕ) (A : Fin k → Fin 5 → ZMod 3) (hA : ∀ i, ∑ x : Fin 5, A i x = 0) :
    p539_ua k A ∈ ⁅p539_G k, p539_G k⁆ := by
  have e : p539_ua k A = ⁅p539_ua k (fun i => p539_U (A i)), p539_tf k (finRotate 5)⁆ := by
    rw [p539_comm_ua]
    congr 1
    funext i x
    exact (p539_U_eq (A i) (hA i) x).symm
  rw [e]
  exact Subgroup.commutator_mem_commutator (p539_ua_mem_G k _ (fun i => p539_U_sum (A i)))
    (p539_tf_mem_G k _ p539_rot_mem)

theorem p539_ub_mem (k : ℕ) (B : Fin 5 → Fin k → ZMod 3) (hB : ∀ j, ∑ x : Fin 5, B x j = 0) :
    p539_ub k B ∈ ⁅p539_G k, p539_G k⁆ := by
  have e : p539_ub k B =
      ⁅p539_ub k (fun x j => p539_U (fun y => B y j) x), p539_tf k (finRotate 5)⁆ := by
    rw [p539_comm_ub]
    congr 1
    funext x j
    exact (p539_U_eq (fun y => B y j) (hB j) x).symm
  rw [e]
  exact Subgroup.commutator_mem_commutator
    (p539_ub_mem_G k _ (fun j => p539_U_sum (fun y => B y j))) (p539_tf_mem_G k _ p539_rot_mem)

def p539_w : Fin 5 → ZMod 3 := ![1, -1, 0, 0, 0]
def p539_w' : Fin 5 → ZMod 3 := ![-1, 1, 0, 0, 0]

theorem p539_w_sum : ∑ x : Fin 5, p539_w x = 0 := by
  rw [Fin.sum_univ_five]
  decide

theorem p539_w'_sum : ∑ x : Fin 5, p539_w' x = 0 := by
  rw [Fin.sum_univ_five]
  decide

theorem p539_ww' : ∑ x : Fin 5, p539_w x * p539_w' x = 1 := by
  rw [Fin.sum_univ_five]
  decide

theorem p539_zrow_mem (k : ℕ) (C : Fin k → Fin k → ZMod 3) (i0 : Fin k) :
    p539_zc k (fun i j => if i = i0 then C i j else 0) ∈ ⁅p539_G k, p539_G k⁆ := by
  have e : p539_zc k (fun i j => if i = i0 then C i j else 0) =
      ⁅p539_ua k (fun i x => if i = i0 then p539_w x else 0),
        p539_ub k (fun x j => p539_w' x * C i0 j)⁆ := by
    rw [p539_comm_ab]
    congr 1
    funext i j
    by_cases h : i = i0
    · subst h
      simp only [if_true, ← mul_assoc, ← Finset.sum_mul, p539_ww', one_mul]
    · simp only [if_neg h, zero_mul, Finset.sum_const_zero]
  rw [e]
  refine Subgroup.commutator_mem_commutator (p539_ua_mem_G k _ ?_) (p539_ub_mem_G k _ ?_)
  · intro i
    by_cases h : i = i0
    · simp only [if_pos h]
      exact p539_w_sum
    · simp only [if_neg h, Finset.sum_const_zero]
  · intro j
    simp only [← Finset.sum_mul, p539_w'_sum, zero_mul]

theorem p539_zc_mem (k : ℕ) (C : Fin k → Fin k → ZMod 3) :
    p539_zc k C ∈ ⁅p539_G k, p539_G k⁆ := by
  have h : ∀ T : Finset (Fin k),
      p539_zc k (fun i j => if i ∈ T then C i j else 0) ∈ ⁅p539_G k, p539_G k⁆ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : (fun (i : Fin k) (j : Fin k) => if i ∈ (∅ : Finset (Fin k)) then C i j else 0) =
          fun _ _ => 0 := by
        funext i j
        exact if_neg (Finset.notMem_empty i)
      rw [e]
      exact Subgroup.one_mem _
    | insert a T ha ih =>
      have e : (fun (i : Fin k) (j : Fin k) => if i ∈ insert a T then C i j else 0) =
          fun i j => (if i = a then C i j else 0) + (if i ∈ T then C i j else 0) := by
        funext i j
        by_cases h1 : i = a
        · subst h1
          rw [if_pos (Finset.mem_insert_self i T), if_pos rfl, if_neg ha, add_zero]
        · by_cases h2 : i ∈ T
          · rw [if_pos (Finset.mem_insert_of_mem h2), if_neg h1, if_pos h2, zero_add]
          · rw [if_neg (fun h => (Finset.mem_insert.mp h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
      rw [e, ← p539_zc_mul]
      exact Subgroup.mul_mem _ (p539_zrow_mem k C a) ih
  have e : C = fun i j => if i ∈ (Finset.univ : Finset (Fin k)) then C i j else 0 := by
    funext i j
    exact (if_pos (Finset.mem_univ i)).symm
  rw [e]
  exact h Finset.univ

theorem p539_tf_mem (k : ℕ) (s : Equiv.Perm (Fin 5)) (hs : s ∈ alternatingGroup (Fin 5)) :
    p539_tf k s ∈ ⁅p539_G k, p539_G k⁆ := by
  have h1 : Subgroup.map (p539_ts k) (alternatingGroup (Fin 5)) ≤ p539_G k := by
    rintro _ ⟨t, ht, rfl⟩
    exact p539_tf_mem_G k t ht
  have h5 : 5 ≤ Nat.card (Fin 5) := le_of_eq (Nat.card_fin 5).symm
  have h2 : s ∈ ⁅alternatingGroup (Fin 5), alternatingGroup (Fin 5)⁆ := by
    rw [commutator_alternatingGroup_eq_self h5]
    exact hs
  have h3 := Subgroup.mem_map_of_mem (p539_ts k) h2
  rw [Subgroup.map_commutator] at h3
  exact Subgroup.commutator_mono h1 h1 h3

theorem p539_G_le (k : ℕ) : p539_G k ≤ ⁅p539_G k, p539_G k⁆ := by
  intro g hg
  obtain ⟨h1, h2, h3⟩ := (p539_mem_G g).mp hg
  rw [p539_decomp g]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (p539_zc_mem k _)
    (p539_ua_mem k _ ?_)) (p539_ub_mem k _ h3)) (p539_tf_mem k _ h1)
  intro i
  rw [Equiv.sum_comp (g.s⁻¹) (g.a i)]
  exact h2 i

theorem p539_perfect (k : ℕ) : commutator ↥(p539_G k) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : p539_H k) ∈ ⁅p539_G k, p539_G k⁆ := p539_G_le k x.2
  rw [← Subgroup.map_subtype_commutator] at hx
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
  have hyx' : y = x := Subtype.ext hyx
  rw [← hyx']
  exact hy

-- MODULE 3: counting - an element outside the c-th power of the commutator set
theorem p539_zc_central (k : ℕ) (C : Fin k → Fin k → ZMod 3) (g : p539_H k) :
    p539_zc k C * g = g * p539_zc k C := by
  apply p539_ext
  · simp only [p539_mul_s, p539_zc_s, one_mul, mul_one]
  · funext i x
    simp only [p539_mul_a, p539_zc_a, p539_zc_s, Equiv.Perm.one_apply, add_zero, zero_add]
  · funext x j
    simp only [p539_mul_b, p539_zc_b, p539_zc_s, inv_one, Equiv.Perm.one_apply, add_zero, zero_add]
  · funext i j
    simp only [p539_mul_c, p539_zc_c, p539_zc_a, p539_zc_b, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
    ring

def p539_emb (k : ℕ)
    (p : Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) : p539_H k :=
  ⟨p.1, p.2.1, p.2.2, fun _ _ => 0⟩

theorem p539_emb_s (k : ℕ)
    (p : Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) :
    (p539_emb k p).s = p.1 := rfl
theorem p539_emb_a (k : ℕ)
    (p : Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) :
    (p539_emb k p).a = p.2.1 := rfl
theorem p539_emb_b (k : ℕ)
    (p : Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) :
    (p539_emb k p).b = p.2.2 := rfl
theorem p539_emb_c (k : ℕ)
    (p : Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) :
    (p539_emb k p).c = fun _ _ => 0 := rfl

theorem p539_split {k : ℕ} (g : p539_H k) :
    p539_zc k g.c * p539_emb k (g.s, g.a, g.b) = g := by
  apply p539_ext
  · simp only [p539_mul_s, p539_zc_s, p539_emb_s, one_mul]
  · funext i x
    simp only [p539_mul_a, p539_zc_a, p539_emb_a, add_zero]
  · funext x j
    simp only [p539_mul_b, p539_zc_b, p539_zc_s, p539_emb_b, inv_one, Equiv.Perm.one_apply, zero_add]
  · funext i j
    simp only [p539_mul_c, p539_zc_c, p539_zc_a, p539_emb_c, zero_mul, Finset.sum_const_zero, add_zero]

theorem p539_comm_cl {G : Type*} [Group G] (z g h : G) (hz : ∀ y : G, z * y = y * z) :
    ⁅z * g, h⁆ = ⁅g, h⁆ := by
  apply p539_comm_of_eq
  have e1 : ⁅g, h⁆ * h * (z * g) = ⁅g, h⁆ * (h * z) * g := by group
  have e2 : ⁅g, h⁆ * (z * h) * g = (⁅g, h⁆ * z) * (h * g) := by group
  have e3 : z * ⁅g, h⁆ * (h * g) = z * g * h := by
    rw [commutatorElement_def]
    group
  rw [e1, ← hz h, e2, ← hz ⁅g, h⁆, e3]

theorem p539_comm_cr {G : Type*} [Group G] (z g h : G) (hz : ∀ y : G, z * y = y * z) :
    ⁅g, z * h⁆ = ⁅g, h⁆ := by
  have e := congrArg (fun y => y⁻¹) (p539_comm_cl z h g hz)
  simp only [commutatorElement_inv] at e
  exact e

theorem p539_comm_core {k : ℕ} (g h : p539_H k) :
    ⁅g, h⁆ = ⁅p539_emb k (g.s, g.a, g.b), p539_emb k (h.s, h.a, h.b)⁆ := by
  have e1 := p539_comm_cl (p539_zc k g.c) (p539_emb k (g.s, g.a, g.b))
    (p539_zc k h.c * p539_emb k (h.s, h.a, h.b)) (p539_zc_central k g.c)
  have e2 := p539_comm_cr (p539_zc k h.c) (p539_emb k (g.s, g.a, g.b))
    (p539_emb k (h.s, h.a, h.b)) (p539_zc_central k h.c)
  rw [p539_split g, p539_split h] at e1
  rw [p539_split h] at e2
  exact e1.trans e2

theorem p539_cover (k c : ℕ) (y : p539_H k) (hy : y ∈ (commutatorSet (p539_H k)) ^ c) :
    ∃ f : Fin c → (Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) ×
        (Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)),
      (List.ofFn fun i => ⁅p539_emb k (f i).1, p539_emb k (f i).2⁆).prod = y := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hy
  have h : ∀ i, ∃ p : (Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) ×
      (Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)),
      ⁅p539_emb k p.1, p539_emb k p.2⁆ = (f i : p539_H k) := by
    intro i
    obtain ⟨g, h, e⟩ := mem_commutatorSet_iff.mp (f i).2
    exact ⟨((g.s, g.a, g.b), (h.s, h.a, h.b)), (p539_comm_core g h).symm.trans e⟩
  choose F hF using h
  exact ⟨F, by simp only [hF]⟩

theorem p539_zc_inj (k : ℕ) : Function.Injective (p539_zc k) := by
  intro C D h
  exact congrArg p539_H.c h

theorem p539_card_core (k : ℕ) :
    Nat.card (Equiv.Perm (Fin 5) × (Fin k → Fin 5 → ZMod 3) × (Fin 5 → Fin k → ZMod 3)) ≤
      3 ^ (10 * k + 5) := by
  have c1 : Nat.card (Equiv.Perm (Fin 5)) = Nat.factorial 5 := by
    rw [Nat.card_perm, Nat.card_fin]
  have c2 : Nat.card (Fin k → Fin 5 → ZMod 3) = 3 ^ (5 * k) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod, ← pow_mul]
  have c3 : Nat.card (Fin 5 → Fin k → ZMod 3) = 3 ^ (k * 5) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod, ← pow_mul]
  have hf : Nat.factorial 5 ≤ 3 ^ 5 := by decide
  rw [Nat.card_prod, Nat.card_prod, c1, c2, c3]
  calc Nat.factorial 5 * (3 ^ (5 * k) * 3 ^ (k * 5)) ≤ 3 ^ 5 * (3 ^ (5 * k) * 3 ^ (k * 5)) :=
        Nat.mul_le_mul_right _ hf
    _ = 3 ^ (10 * k + 5) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

theorem p539_count_aux (c k : ℕ) (hk : k = 20 * c + 10) :
    ∃ C : Fin k → Fin k → ZMod 3, p539_zc k C ∉ (commutatorSet (p539_H k)) ^ c := by
  by_contra hcon
  have hall : ∀ C : Fin k → Fin k → ZMod 3, p539_zc k C ∈ (commutatorSet (p539_H k)) ^ c := by
    intro C
    by_contra hC
    exact hcon ⟨C, hC⟩
  have h := fun C => p539_cover k c (p539_zc k C) (hall C)
  choose F hF using h
  have hinj : Function.Injective F := by
    intro C D hCD
    apply p539_zc_inj k
    rw [← hF C, ← hF D, hCD]
  have hZ : Finite (ZMod 3) := (inferInstance : Finite (Fin 3))
  have hS : Finite (Equiv.Perm (Fin 5)) := Equiv.finite_right
  have hA : Finite (Fin k → Fin 5 → ZMod 3) := Pi.finite
  have hB : Finite (Fin 5 → Fin k → ZMod 3) := Pi.finite
  have hle := Nat.card_le_card_of_injective F hinj
  have cZ : Nat.card (Fin k → Fin k → ZMod 3) = 3 ^ (k * k) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul]
  rw [cZ, Nat.card_fun, Nat.card_fin, Nat.card_prod] at hle
  have h2 := Nat.pow_le_pow_left (Nat.mul_le_mul (p539_card_core k) (p539_card_core k)) c
  have h3 := hle.trans h2
  rw [← pow_add, ← pow_mul] at h3
  have h4 : k * k ≤ (10 * k + 5 + (10 * k + 5)) * c :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℕ) < 3)).mp h3
  subst hk
  nlinarith [h4]

theorem p539_count (c : ℕ) : ∃ C : Fin (20 * c + 10) → Fin (20 * c + 10) → ZMod 3,
    p539_zc (20 * c + 10) C ∉ (commutatorSet (p539_H (20 * c + 10))) ^ c :=
  p539_count_aux c (20 * c + 10) rfl

-- MODULE 4: perfect groups whose unrestricted product is not perfect
theorem p539_second : ∃ (G : ℕ → Type) (_ : ∀ i, Group (G i)),
    (∀ i, commutator (G i) = ⊤) ∧ commutator ((i : ℕ) → G i) ≠ ⊤ := by
  have h : ∀ i : ℕ, ∃ y : ↥(p539_G (20 * i + 10)),
      y ∉ (commutatorSet ↥(p539_G (20 * i + 10))) ^ i := by
    intro i
    obtain ⟨C, hC⟩ := p539_count i
    refine ⟨⟨p539_zc (20 * i + 10) C, p539_zc_mem_G (20 * i + 10) C⟩, fun hy => hC ?_⟩
    exact p539_map_pow (p539_G (20 * i + 10)).subtype i _ hy
  choose x hx using h
  refine ⟨fun i => ↥(p539_G (20 * i + 10)), fun i => Subgroup.toGroup (p539_G (20 * i + 10)),
    fun i => p539_perfect (20 * i + 10), ?_⟩
  intro htop
  have hx' := Eq.mpr (congrArg (fun K => x ∈ K) htop) (Subgroup.mem_top x)
  obtain ⟨c, hc⟩ := (p539_main1 (fun i => ↥(p539_G (20 * i + 10))) x).mp hx'
  exact hx c (hc c)

end Mo35397Corrected

open scoped Pointwise commutatorElement in
open OMA.S_mo_35397 Mo35397Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_35397.main := by
  refine ⟨?_, p539_second⟩
  intro ι G _ x
  exact p539_main1 G x
