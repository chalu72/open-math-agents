import OMAStatements.S_mo_368023

import Mathlib

/-!
# Every alternating trihomomorphism on a finitely generated abelian group is the skew of a 3-cocycle

First conjunct: the cocycle (-1)^(abc) on Z/2, as in the original statement.

Second conjunct, following the sketch in issue 334702. Expanding t(a+b, a+b, c) = 1 and t(a, b+c, b+c) = 1 shows
that t is antisymmetric in the first two and in the last two arguments, hence t(a, b, a) = 1 as well. Write A as
a direct sum of cyclic groups; this gives finitely many additive endomorphisms π_i with sum the identity, each
with image in a cyclic subgroup. Then t(a, b, c) is the product of t(π_i a, π_j b, π_k c) over all triples
(i, j, k), and the factors with two equal indices are 1. Put d(a, b, c) = ∏_{i<j<k} t(π_i a, π_j b, π_k c). It is
multiplicative in each argument, so the cocycle expression cancels, and the six terms of its skew are, by
antisymmetry, the factors of t(a, b, c) over the six orderings of each i < j < k.
-/

namespace Mo368023Corrected
open OMA.S_mo_368023

/-- A multiplicative function on an additive group sends `0` to `1`. -/
theorem p404_zero {A : Type} [AddCommGroup A] (h : A → ℂˣ) (hm : ∀ x y, h (x + y) = h x * h y) :
    h 0 = 1 := by
  have h1 := hm 0 0
  rw [add_zero] at h1
  exact (mul_eq_left.mp h1.symm)

/-- A multiplicative function turns finite sums into finite products. -/
theorem p404_sum {A : Type} [AddCommGroup A] (h : A → ℂˣ) (hm : ∀ x y, h (x + y) = h x * h y)
    {ι : Type} (s : Finset ι) (x : ι → A) :
    h (∑ i ∈ s, x i) = ∏ i ∈ s, h (x i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty]
    exact p404_zero h hm
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hm, ih]

/-- A multiplicative function that is trivial at `e` is trivial on the multiples of `e`. -/
theorem p404_zsmul {A : Type} [AddCommGroup A] (h : A → ℂˣ) (hm : ∀ x y, h (x + y) = h x * h y)
    (e : A) (he : h e = 1) (z : ℤ) : h (z • e) = 1 := by
  have key : ∀ n : ℕ, h (n • e) = 1 := by
    intro n
    induction n with
    | zero => rw [zero_smul]; exact p404_zero h hm
    | succ n ih => rw [succ_nsmul, hm, ih, he, mul_one]
  have hneg : ∀ x, h x = 1 → h (-x) = 1 := by
    intro x hx
    have h2 := hm x (-x)
    rw [add_neg_cancel, p404_zero h hm, hx, one_mul] at h2
    exact h2.symm
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul]; exact key n
  · rw [neg_smul, natCast_zsmul]; exact hneg _ (key n)

/-- A bimultiplicative function trivial at `(e, e)` is trivial on pairs of multiples of `e`. -/
theorem p404_cyc {A : Type} [AddCommGroup A] (u : A → A → ℂˣ)
    (h1 : ∀ x x' y, u (x + x') y = u x y * u x' y) (h2 : ∀ x y y', u x (y + y') = u x y * u x y')
    (e : A) (he : u e e = 1) (z z' : ℤ) : u (z • e) (z' • e) = 1 :=
  p404_zsmul (fun y => u (z • e) y) (fun y y' => h2 _ y y') e
    (p404_zsmul (fun x => u x e) (fun x x' => h1 x x' e) e he z) z'

/-- Triple product over a finite index type. -/
noncomputable def p404_S {ι : Type} [Fintype ι] (g : ι → ι → ι → ℂˣ) : ℂˣ :=
  ∏ i, ∏ j, ∏ k, g i j k

theorem p404_S_swap23 {ι : Type} [Fintype ι] (g : ι → ι → ι → ℂˣ) :
    p404_S g = p404_S (fun i j k => g i k j) :=
  Finset.prod_congr rfl (fun _ _ => Finset.prod_comm)

theorem p404_S_swap12 {ι : Type} [Fintype ι] (g : ι → ι → ι → ℂˣ) :
    p404_S g = p404_S (fun i j k => g j i k) :=
  Finset.prod_comm

theorem p404_S_mul {ι : Type} [Fintype ι] (g g' : ι → ι → ι → ℂˣ) :
    p404_S (fun i j k => g i j k * g' i j k) = p404_S g * p404_S g' := by
  unfold p404_S
  simp only [Finset.prod_mul_distrib]

theorem p404_S_one {ι : Type} [Fintype ι] :
    p404_S (fun (_ _ _ : ι) => (1 : ℂˣ)) = 1 := by
  unfold p404_S
  simp only [Finset.prod_const_one]

theorem p404_S_inv {ι : Type} [Fintype ι] (g g' : ι → ι → ι → ℂˣ)
    (h : ∀ i j k, g i j k * g' i j k = 1) : (p404_S g)⁻¹ = p404_S g' := by
  apply inv_eq_of_mul_eq_one_right
  rw [← p404_S_mul, ← p404_S_one (ι := ι)]
  congr 1
  funext i j k
  exact h i j k

/-- The combinatorial heart: a triple product of a function that is trivial on triples with a
repeated index splits into the six products over increasing triples. -/
theorem p404_comb {ι : Type} [Fintype ι] [LinearOrder ι] (f : ι → ι → ι → ℂˣ)
    (r12 : ∀ i k, f i i k = 1) (r23 : ∀ i j, f i j j = 1) (r13 : ∀ i j, f i j i = 1) :
    p404_S f =
      p404_S (fun i j k => if i < j ∧ j < k then f i j k else 1) *
      p404_S (fun i j k => if i < j ∧ j < k then f i k j else 1) *
      p404_S (fun i j k => if i < j ∧ j < k then f k i j else 1) *
      p404_S (fun i j k => if i < j ∧ j < k then f j i k else 1) *
      p404_S (fun i j k => if i < j ∧ j < k then f j k i else 1) *
      p404_S (fun i j k => if i < j ∧ j < k then f k j i else 1) := by
  have e2 : p404_S (fun i j k => if i < k ∧ k < j then f i j k else 1) =
      p404_S (fun i j k => if i < j ∧ j < k then f i k j else 1) := p404_S_swap23 _
  have e3 : p404_S (fun i j k => if j < k ∧ k < i then f i j k else 1) =
      p404_S (fun i j k => if i < j ∧ j < k then f k i j else 1) :=
    (p404_S_swap12 _).trans (p404_S_swap23 _)
  have e4 : p404_S (fun i j k => if j < i ∧ i < k then f i j k else 1) =
      p404_S (fun i j k => if i < j ∧ j < k then f j i k else 1) := p404_S_swap12 _
  have e5 : p404_S (fun i j k => if k < i ∧ i < j then f i j k else 1) =
      p404_S (fun i j k => if i < j ∧ j < k then f j k i else 1) :=
    (p404_S_swap23 _).trans (p404_S_swap12 _)
  have e6 : p404_S (fun i j k => if k < j ∧ j < i then f i j k else 1) =
      p404_S (fun i j k => if i < j ∧ j < k then f k j i else 1) :=
    ((p404_S_swap12 _).trans (p404_S_swap23 _)).trans (p404_S_swap12 _)
  rw [← e2, ← e3, ← e4, ← e5, ← e6, ← p404_S_mul, ← p404_S_mul, ← p404_S_mul, ← p404_S_mul,
    ← p404_S_mul]
  congr 1
  funext i j k
  rcases lt_trichotomy i j with h1 | h1 | h1 <;> rcases lt_trichotomy j k with h2 | h2 | h2 <;>
    rcases lt_trichotomy i k with h3 | h3 | h3 <;>
    first
    | (exfalso; order)
    | (subst h1; simp [r12])
    | (subst h2; simp [r23])
    | (subst h3; simp [r13])
    | simp [h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]


theorem p404_five (p q r s : ℂˣ) : p * (q * p)⁻¹ * (s * q) * (r * s)⁻¹ * r = 1 := by
  have e : p * (q * p)⁻¹ * (s * q) * (r * s)⁻¹ * r =
      (p * p⁻¹) * (q⁻¹ * q) * (s * s⁻¹) * (r⁻¹ * r) := by
    rw [mul_inv_rev, mul_inv_rev]
    ac_rfl
  rw [e, mul_inv_cancel, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel, mul_one, mul_one, mul_one]

theorem p404_ite_mul (c : Prop) [Decidable c] (x y : ℂˣ) :
    (if c then x * y else 1) = (if c then x else 1) * (if c then y else 1) := by
  split_ifs
  · rfl
  · exact (mul_one 1).symm

theorem p404_ite_one (c : Prop) [Decidable c] (x y : ℂˣ) (h : x * y = 1) :
    (if c then x else 1) * (if c then y else 1) = 1 := by
  split_ifs
  · exact h
  · exact mul_one 1

/-- Surjectivity for a group with a finite ordered family of coordinate endomorphisms with
cyclic images that add up to the identity. -/
theorem p404_core {A : Type} [AddCommGroup A] {ι : Type} [Fintype ι] [LinearOrder ι]
    (π : ι → A →+ A) (hsum : ∀ a, ∑ i, π i a = a)
    (hcyc : ∀ i, ∃ e : A, ∀ a, ∃ z : ℤ, π i a = z • e)
    (t : A → A → A → ℂˣ)
    (h1 : ∀ a a' b c, t (a + a') b c = t a b c * t a' b c)
    (h2 : ∀ a b b' c, t a (b + b') c = t a b c * t a b' c)
    (h3 : ∀ a b c c', t a b (c + c') = t a b c * t a b c')
    (h12 : ∀ a b, t a a b = 1) (h23 : ∀ a b, t a b b = 1) :
    ∃ d : A → A → A → ℂˣ,
      (∀ a b c x : A, d b c x * (d (a + b) c x)⁻¹ * d a (b + c) x * (d a b (c + x))⁻¹ * d a b c = 1) ∧
      ∀ a b c : A, d a b c * (d a c b)⁻¹ * d b c a * (d b a c)⁻¹ * d c a b * (d c b a)⁻¹ = t a b c := by
  have s12 : ∀ a b c, t a b c * t b a c = 1 := by
    intro a b c
    have h := h12 (a + b) c
    rw [h1, h2, h2, h12, h12, one_mul, mul_one] at h
    exact h
  have s23 : ∀ a b c, t a b c * t a c b = 1 := by
    intro a b c
    have h := h23 a (b + c)
    rw [h2, h3, h3, h23, h23, one_mul, mul_one] at h
    exact h
  have s13 : ∀ a b, t a b a = 1 := by
    intro a b
    have h := s23 a b a
    rw [h12, mul_one] at h
    exact h
  have cyc : ∀ a b c, t a b c = t c a b := by
    intro a b c
    exact mul_right_cancel ((s23 a b c).trans (s12 c a b).symm)
  have s13' : ∀ a b c, t a b c * t c b a = 1 := by
    intro a b c
    rw [cyc a b c]
    exact s23 c a b
  have r12 : ∀ a b c i k, t (π i a) (π i b) (π k c) = 1 := by
    intro a b c i k
    obtain ⟨e, he⟩ := hcyc i
    obtain ⟨z, hz⟩ := he a
    obtain ⟨z', hz'⟩ := he b
    rw [hz, hz']
    exact p404_cyc (fun x y => t x y (π k c)) (fun x x' y => h1 x x' y _)
      (fun x y y' => h2 x y y' _) e (h12 e _) z z'
  have r23 : ∀ a b c i j, t (π i a) (π j b) (π j c) = 1 := by
    intro a b c i j
    obtain ⟨e, he⟩ := hcyc j
    obtain ⟨z, hz⟩ := he b
    obtain ⟨z', hz'⟩ := he c
    rw [hz, hz']
    exact p404_cyc (fun x y => t (π i a) x y) (fun x x' y => h2 _ x x' y)
      (fun x y y' => h3 _ x y y') e (h23 _ e) z z'
  have r13 : ∀ a b c i j, t (π i a) (π j b) (π i c) = 1 := by
    intro a b c i j
    obtain ⟨e, he⟩ := hcyc i
    obtain ⟨z, hz⟩ := he a
    obtain ⟨z', hz'⟩ := he c
    rw [hz, hz']
    exact p404_cyc (fun x y => t x (π j b) y) (fun x x' y => h1 x x' _ y)
      (fun x y y' => h3 x _ y y') e (s13 e _) z z'
  have key : ∀ a b c, t a b c = p404_S (fun i j k => t (π i a) (π j b) (π k c)) := by
    intro a b c
    have e0 : t a b c = t (∑ i, π i a) (∑ j, π j b) (∑ k, π k c) := by
      rw [hsum, hsum, hsum]
    rw [e0]
    unfold p404_S
    refine (p404_sum (fun x => t x (∑ j, π j b) (∑ k, π k c)) (fun x y => h1 x y _ _)
      Finset.univ (fun i => π i a)).trans ?_
    refine Finset.prod_congr rfl (fun i _ => ?_)
    refine (p404_sum (fun y => t (π i a) y (∑ k, π k c)) (fun x y => h2 _ x y _)
      Finset.univ (fun j => π j b)).trans ?_
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact p404_sum (fun z => t (π i a) (π j b) z) (fun x y => h3 _ _ x y)
      Finset.univ (fun k => π k c)
  refine ⟨fun a b c => p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c) else 1),
    ?_, ?_⟩
  · have hd1 : ∀ a a' b c,
        p404_S (fun i j k => if i < j ∧ j < k then t (π i (a + a')) (π j b) (π k c) else 1) =
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c) else 1) *
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a') (π j b) (π k c) else 1) := by
      intro a a' b c
      rw [← p404_S_mul]
      congr 1
      funext i j k
      rw [map_add, h1]
      exact p404_ite_mul _ _ _
    have hd2 : ∀ a b b' c,
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j (b + b')) (π k c) else 1) =
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c) else 1) *
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b') (π k c) else 1) := by
      intro a b b' c
      rw [← p404_S_mul]
      congr 1
      funext i j k
      rw [map_add, h2]
      exact p404_ite_mul _ _ _
    have hd3 : ∀ a b c c',
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k (c + c')) else 1) =
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c) else 1) *
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c') else 1) := by
      intro a b c c'
      rw [← p404_S_mul]
      congr 1
      funext i j k
      rw [map_add, h3]
      exact p404_ite_mul _ _ _
    intro a b c x
    show p404_S (fun i j k => if i < j ∧ j < k then t (π i b) (π j c) (π k x) else 1) *
      (p404_S (fun i j k => if i < j ∧ j < k then t (π i (a + b)) (π j c) (π k x) else 1))⁻¹ *
      p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j (b + c)) (π k x) else 1) *
      (p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k (c + x)) else 1))⁻¹ *
      p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c) else 1) = 1
    rw [hd1, hd2, hd3]
    exact p404_five _ _ _ _
  · intro a b c
    show p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j b) (π k c) else 1) *
      (p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j c) (π k b) else 1))⁻¹ *
      p404_S (fun i j k => if i < j ∧ j < k then t (π i b) (π j c) (π k a) else 1) *
      (p404_S (fun i j k => if i < j ∧ j < k then t (π i b) (π j a) (π k c) else 1))⁻¹ *
      p404_S (fun i j k => if i < j ∧ j < k then t (π i c) (π j a) (π k b) else 1) *
      (p404_S (fun i j k => if i < j ∧ j < k then t (π i c) (π j b) (π k a) else 1))⁻¹ = t a b c
    have e2 : (p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π j c) (π k b) else 1))⁻¹ =
        p404_S (fun i j k => if i < j ∧ j < k then t (π i a) (π k b) (π j c) else 1) :=
      p404_S_inv _ _ (fun i j k => p404_ite_one _ _ _ (s23 _ _ _))
    have e3 : p404_S (fun i j k => if i < j ∧ j < k then t (π i b) (π j c) (π k a) else 1) =
        p404_S (fun i j k => if i < j ∧ j < k then t (π k a) (π i b) (π j c) else 1) := by
      congr 1
      funext i j k
      rw [cyc (π i b) (π j c) (π k a)]
    have e4 : (p404_S (fun i j k => if i < j ∧ j < k then t (π i b) (π j a) (π k c) else 1))⁻¹ =
        p404_S (fun i j k => if i < j ∧ j < k then t (π j a) (π i b) (π k c) else 1) :=
      p404_S_inv _ _ (fun i j k => p404_ite_one _ _ _ (s12 _ _ _))
    have e5 : p404_S (fun i j k => if i < j ∧ j < k then t (π i c) (π j a) (π k b) else 1) =
        p404_S (fun i j k => if i < j ∧ j < k then t (π j a) (π k b) (π i c) else 1) := by
      congr 1
      funext i j k
      rw [← cyc (π j a) (π k b) (π i c)]
    have e6 : (p404_S (fun i j k => if i < j ∧ j < k then t (π i c) (π j b) (π k a) else 1))⁻¹ =
        p404_S (fun i j k => if i < j ∧ j < k then t (π k a) (π j b) (π i c) else 1) :=
      p404_S_inv _ _ (fun i j k => p404_ite_one _ _ _ (s13' _ _ _))
    rw [e2, e3, e4, e5, e6, key a b c]
    exact (p404_comb (fun i j k => t (π i a) (π j b) (π k c)) (fun i k => r12 a b c i k)
      (fun i j => r23 a b c i j) (fun i j => r13 a b c i j)).symm

/-- A finitely generated abelian group has coordinate endomorphisms with cyclic images. -/
theorem p404_decomp (A : Type) [AddCommGroup A] [AddGroup.FG A] :
    ∃ (m : ℕ) (π : Fin m → A →+ A), (∀ a, ∑ i, π i a = a) ∧
      ∀ i, ∃ e : A, ∀ a, ∃ z : ℤ, π i a = z • e := by
  classical
  obtain ⟨n, ι, _, p, _, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let P : Fin n ⊕ ι → A →+ A := fun q =>
    Sum.rec (motive := fun _ => A →+ A)
      (fun i => AddMonoidHom.mk' (fun a => f.symm (Finsupp.single i ((f a).1 i), 0)) (by
        intro a b
        rw [← map_add f.symm, Prod.mk_add_mk, add_zero, ← Finsupp.single_add, ← Finsupp.add_apply,
          ← Prod.fst_add, ← map_add f]))
      (fun j => AddMonoidHom.mk'
        (fun a => f.symm (0, DirectSum.of (fun i => ZMod (p i ^ e i)) j ((f a).2 j))) (by
        intro a b
        rw [← map_add f.symm, Prod.mk_add_mk, add_zero,
          ← map_add (DirectSum.of (fun i => ZMod (p i ^ e i)) j), ← DirectSum.add_apply,
          ← Prod.snd_add, ← map_add f])) q
  have hP : ∀ a, ∑ q, P q a = a := by
    intro a
    rw [Fintype.sum_sum_type]
    have hA : ∑ i : Fin n, P (Sum.inl i) a = f.symm ((f a).1, 0) := by
      show ∑ i : Fin n, f.symm (Finsupp.single i ((f a).1 i), 0) = _
      rw [← map_sum]
      congr 1
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact Finsupp.univ_sum_single _
      · rw [Prod.snd_sum]
        exact Finset.sum_const_zero
    have hB : ∑ j : ι, P (Sum.inr j) a = f.symm (0, (f a).2) := by
      show ∑ j : ι, f.symm (0, DirectSum.of (fun i => ZMod (p i ^ e i)) j ((f a).2 j)) = _
      rw [← map_sum]
      congr 1
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact Finset.sum_const_zero
      · rw [Prod.snd_sum]
        exact DirectSum.sum_univ_of _
    rw [hA, hB, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact f.symm_apply_apply a
  have hC : ∀ q, ∃ e : A, ∀ a, ∃ z : ℤ, P q a = z • e := by
    intro q
    rcases q with i | j
    · refine ⟨f.symm (Finsupp.single i 1, 0), fun a => ⟨(f a).1 i, ?_⟩⟩
      show f.symm (Finsupp.single i ((f a).1 i), 0) = _
      rw [← map_zsmul, Prod.smul_mk, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
    · refine ⟨f.symm (0, DirectSum.of (fun i => ZMod (p i ^ e i)) j 1),
        fun a => ⟨ZMod.cast ((f a).2 j), ?_⟩⟩
      show f.symm (0, DirectSum.of (fun i => ZMod (p i ^ e i)) j ((f a).2 j)) = _
      rw [← map_zsmul, Prod.smul_mk, smul_zero, ← map_zsmul, zsmul_one, ZMod.intCast_zmod_cast]
  refine ⟨Fintype.card (Fin n ⊕ ι), fun k => P ((Fintype.equivFin (Fin n ⊕ ι)).symm k), ?_, ?_⟩
  · intro a
    rw [Equiv.sum_comp (Fintype.equivFin (Fin n ⊕ ι)).symm (fun q => P q a)]
    exact hP a
  · intro k
    exact hC _

/-- The sign cochain on `ZMod 2` with values in the units of the integers. -/
def p404_d0 (a b c : ZMod 2) : ℤˣ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

theorem p404_d0_cocycle : ∀ a b c x : ZMod 2,
    p404_d0 b c x * (p404_d0 (a + b) c x)⁻¹ * p404_d0 a (b + c) x * (p404_d0 a b (c + x))⁻¹ *
      p404_d0 a b c = 1 := by
  decide

theorem p404_d0_skew : ∀ a b c : ZMod 2,
    p404_d0 a b c * (p404_d0 a c b)⁻¹ * p404_d0 b c a * (p404_d0 b a c)⁻¹ * p404_d0 c a b *
      (p404_d0 c b a)⁻¹ = 1 := by
  decide

/-- The original statement: on `ZMod 2` the sign cocycle has trivial skew and is not a coboundary. -/
theorem p404_orig : ∃ d : ZMod 2 → ZMod 2 → ZMod 2 → ℂˣ,
    (∀ a b c x : ZMod 2,
      d b c x * (d (a + b) c x)⁻¹ * d a (b + c) x * (d a b (c + x))⁻¹ * d a b c = 1) ∧
    (∀ a b c : ZMod 2,
      d a b c * (d a c b)⁻¹ * d b c a * (d b a c)⁻¹ * d c a b * (d c b a)⁻¹ = 1) ∧
    ¬ ∃ e : ZMod 2 → ZMod 2 → ℂˣ, ∀ a b c : ZMod 2,
      d a b c = e b c * (e (a + b) c)⁻¹ * e a (b + c) * (e a b)⁻¹ := by
  refine ⟨fun a b c => Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (p404_d0 a b c), ?_, ?_, ?_⟩
  · intro a b c x
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, p404_d0_cocycle, map_one]
  · intro a b c
    rw [← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      p404_d0_skew, map_one]
  · rintro ⟨e, he⟩
    have g1 := he 1 0 1
    have g2 := he 1 1 1
    beta_reduce at g1 g2
    have z1 : p404_d0 1 0 1 = 1 := by decide
    have z2 : p404_d0 1 1 1 = -1 := by decide
    have z3 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [z1, map_one, add_zero, zero_add, inv_mul_cancel_right] at g1
    have g3 : e 0 1 = e 1 0 := mul_inv_eq_one.mp g1.symm
    rw [z2, z3, g3, inv_mul_cancel_right, mul_inv_cancel] at g2
    have g4 := congrArg (fun u : ℂˣ => (u : ℂ)) g2
    simp only [Units.coe_map, Units.val_neg, Units.val_one, MonoidHom.coe_coe, map_neg, map_one] at g4
    norm_num at g4

end Mo368023Corrected

open OMA.S_mo_368023 Mo368023Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  refine ⟨p404_orig, ?_⟩
  intro A _ _ t h1 h2 h3 h12 h23
  obtain ⟨m, π, hs, hc⟩ := p404_decomp A
  exact p404_core π hs hc t h1 h2 h3 h12 h23
