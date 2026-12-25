import OMAStatements.S_mo_279072

import Mathlib

/-!
# The Cauchy filtration statement fails for arbitrary modules

The idea of the counterexample (characteristic 2, three square-zero variables, a module on which x_i·e_j is
symmetric, an alternating pairing that detects x1·(e2 ∧ e3)) is from a comment by Cameron-Lyons in issue 202105.
Here: R = F_2[x1, x2, x3]/(x1², x2², x3²) (three nested dual-number extensions of ZMod 2, used through
`p343_E3`), F = the ideal of square-zero elements of R, G = R², n = 2 and shape {1, 1} (one column of height 2).
- The Schur relations for this shape are trivial (`p343_rel`), so the Schur module of F is the column tensor.
- For a, b, c ∈ F we have c • a = a • c inside F, hence c times the 2×2 determinant
  ι(a⊗g1)ι(b⊗g2) − ι(a⊗g2)ι(b⊗g1) is 0 in the symmetric algebra (`p343_collapse`, `p343_kill`). So every `e` as
  in the statement sends τ = x1 • (mk(colT(x2, x3)) ⊗ mk(colT(g1, g2))) to 0, whatever M and N are; `before` is
  not evaluated.
- τ ≠ 0: multiplication F × F → R is an alternating R-bilinear form (characteristic 2), and so is the
  determinant on G; the product of the induced functionals on Schur F ⊗ Schur G takes the value x1x2x3 ≠ 0 on
  τ (`p343_func`).
So `e` is not injective. The instance `p343_cg` only restates the statement's local instance `columnGroup`.
-/

namespace Mo279072Corrected
open OMA.S_mo_279072
open scoped TensorProduct

theorem p343_dn_char2 (S : Type) [CommRing S] (h2 : ∀ s : S, s + s = 0) (w : DualNumber S) :
    w + w = 0 := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_zero]; exact h2 _
  · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_zero]; exact h2 _

theorem p343_dn_inl_sq (S : Type) [CommRing S] (a : S) (ha : a * a = 0) :
    (TrivSqZeroExt.inl a * TrivSqZeroExt.inl a : DualNumber S) = 0 := by
  rw [← TrivSqZeroExt.inl_mul, ha, TrivSqZeroExt.inl_zero]

theorem p343_dn_inl_eps (S : Type) [CommRing S] (a : S) (ha : a ≠ 0) :
    (TrivSqZeroExt.inl a * DualNumber.eps : DualNumber S) ≠ 0 := by
  intro h
  apply ha
  have h3 := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.snd_eps,
    DualNumber.fst_eps, mul_one, zero_mul, add_zero, TrivSqZeroExt.snd_zero] at h3
  exact h3

theorem p343_E1 : ∃ (S : Type) (_ : CommRing S) (x : S),
    (∀ w : S, w + w = 0) ∧ x * x = 0 ∧ x ≠ 0 := by
  refine ⟨DualNumber (ZMod 2), inferInstance, DualNumber.eps, ?_, DualNumber.eps_mul_eps, ?_⟩
  · exact p343_dn_char2 (ZMod 2) (fun s => CharTwo.add_self_eq_zero s)
  · have h := p343_dn_inl_eps (ZMod 2) 1 one_ne_zero
    rwa [TrivSqZeroExt.inl_one, one_mul] at h

theorem p343_E2 : ∃ (S : Type) (_ : CommRing S) (x y : S),
    (∀ w : S, w + w = 0) ∧ x * x = 0 ∧ y * y = 0 ∧ x * y ≠ 0 := by
  obtain ⟨S, _, x, h2, hx, hne⟩ := p343_E1
  exact ⟨DualNumber S, inferInstance, TrivSqZeroExt.inl x, DualNumber.eps, p343_dn_char2 S h2,
    p343_dn_inl_sq S x hx, DualNumber.eps_mul_eps, p343_dn_inl_eps S x hne⟩

theorem p343_E3 : ∃ (S : Type) (_ : CommRing S) (x y z : S),
    (∀ w : S, w + w = 0) ∧ x * x = 0 ∧ y * y = 0 ∧ z * z = 0 ∧ x * (y * z) ≠ 0 := by
  obtain ⟨S, _, x, y, h2, hx, hy, hne⟩ := p343_E2
  refine ⟨DualNumber S, inferInstance, TrivSqZeroExt.inl x, TrivSqZeroExt.inl y, DualNumber.eps,
    p343_dn_char2 S h2, p343_dn_inl_sq S x hx, p343_dn_inl_sq S y hy, DualNumber.eps_mul_eps, ?_⟩
  rw [← mul_assoc, ← TrivSqZeroExt.inl_mul]
  exact p343_dn_inl_eps S (x * y) hne

def p343_I (R : Type) [CommRing R] (h2 : ∀ w : R, w + w = 0) : Ideal R where
  carrier := {w | w * w = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a * a = 0 := ha
    have hb' : b * b = 0 := hb
    change (a + b) * (a + b) = 0
    have h3 : (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := by ring
    rw [h3, ha', hb', h2 (a * b), add_zero, add_zero]
  zero_mem' := by
    change (0 : R) * 0 = 0
    exact mul_zero 0
  smul_mem' := by
    intro c a ha
    have ha' : a * a = 0 := ha
    change (c • a) * (c • a) = 0
    have h3 : (c • a) * (c • a) = c * c * (a * a) := by
      simp only [smul_eq_mul]; ring
    rw [h3, ha', mul_zero]

theorem p343_swap (R : Type) [CommRing R] (h2 : ∀ w : R, w + w = 0) (a c : ↥(p343_I R h2)) :
    (c : R) • a = (a : R) • c := by
  apply Subtype.ext
  simp only [Submodule.coe_smul, smul_eq_mul]
  exact mul_comm _ _

def p343_shape : Nat.Partition 2 :=
  ⟨{1, 1}, by
    intro i hi
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega, by rfl⟩

theorem p343_h0 : OMA.S_mo_279072.height p343_shape 0 = 2 := by decide

theorem p343_h1 : OMA.S_mo_279072.height p343_shape 1 = 0 := by decide

theorem p343_rel (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E] :
    OMA.S_mo_279072.relations R p343_shape E = ⊥ := by
  unfold OMA.S_mo_279072.relations
  rw [Submodule.span_eq_bot]
  rintro x ⟨t, i, j, hij, J, rfl⟩
  have hfin : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  obtain ⟨hi, hj⟩ := hfin i j hij
  subst hi hj
  have hJ : J = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v
    have hv : (v : ℕ) < OMA.S_mo_279072.height p343_shape 1 := v.2
    have h1 := p343_h1
    omega
  subst hJ
  have hex : OMA.S_mo_279072.exchange t 0 1 ∅ ∅ = t := by
    funext a
    unfold OMA.S_mo_279072.exchange
    simp only [Finset.notMem_empty, if_false, dite_eq_ite, ite_self]
  rw [Finset.card_empty, Finset.powersetCard_zero, Finset.sum_singleton, hex, sub_self]

noncomputable def p343_psi (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E]
    (B : E [⋀^Fin 2]→ₗ[R] R) (m : ℕ) : ⋀[R]^m E →ₗ[R] R :=
  if hm : m = 2 then
    exteriorPower.alternatingMapLinearEquiv (B.domDomCongr (finCongr hm.symm))
  else if hm0 : m = 0 then
    haveI : IsEmpty (Fin m) := ⟨fun i => absurd i.2 (by omega)⟩
    exteriorPower.alternatingMapLinearEquiv (AlternatingMap.constOfIsEmpty R E (Fin m) (1 : R))
  else 0

theorem p343_psi_two (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E]
    (B : E [⋀^Fin 2]→ₗ[R] R) (m : ℕ) (hm : m = 2) (v : Fin m → E) :
    p343_psi R E B m (exteriorPower.ιMulti R m v) = B (fun k => v (Fin.cast hm.symm k)) := by
  unfold p343_psi
  rw [dif_pos hm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem p343_psi_zero (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E]
    (B : E [⋀^Fin 2]→ₗ[R] R) (m : ℕ) (hm : m = 0) (v : Fin m → E) :
    p343_psi R E B m (exteriorPower.ιMulti R m v) = 1 := by
  unfold p343_psi
  rw [dif_neg (by omega), dif_pos hm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

noncomputable def p343_lam (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E]
    (B : E [⋀^Fin 2]→ₗ[R] R) : OMA.S_mo_279072.ColumnTensor R p343_shape E →ₗ[R] R :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
    (fun j => p343_psi R E B (OMA.S_mo_279072.height p343_shape j)))

theorem p343_lam_apply (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E]
    (B : E [⋀^Fin 2]→ₗ[R] R) (t : OMA.S_mo_279072.Tableau p343_shape E) :
    p343_lam R E B (OMA.S_mo_279072.columnTensor R t) =
      B (fun k => t ⟨0, Fin.cast p343_h0.symm k⟩) := by
  unfold p343_lam OMA.S_mo_279072.columnTensor
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, p343_psi_two R E B _ p343_h0,
    p343_psi_zero R E B _ p343_h1, mul_one]

theorem p343_func (R : Type) [CommRing R] (E : Type) [AddCommGroup E] [Module R E]
    (B : E [⋀^Fin 2]→ₗ[R] R) :
    letI := OMA.S_mo_279072.columnGroup R p343_shape E
    ∃ φ : OMA.S_mo_279072.Schur R p343_shape E →ₗ[R] R,
      ∀ t : OMA.S_mo_279072.Tableau p343_shape E,
        φ ((OMA.S_mo_279072.relations R p343_shape E).mkQ (OMA.S_mo_279072.columnTensor R t)) =
          B (fun k => t ⟨0, Fin.cast p343_h0.symm k⟩) := by
  let _ := OMA.S_mo_279072.columnGroup R p343_shape E
  have hle : OMA.S_mo_279072.relations R p343_shape E ≤ LinearMap.ker (p343_lam R E B) := by
    rw [p343_rel]
    exact bot_le
  refine ⟨(OMA.S_mo_279072.relations R p343_shape E).liftQ (p343_lam R E B) hle, ?_⟩
  intro t
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact p343_lam_apply R E B t

noncomputable def p343_BF (R : Type) [CommRing R] (h2 : ∀ w : R, w + w = 0) :
    ↥(p343_I R h2) [⋀^Fin 2]→ₗ[R] R :=
  { (MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
      (fun _ => Submodule.subtype (p343_I R h2)) with
    map_eq_zero_of_eq' := by
      intro v i j hv hij
      change ((MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
        (fun _ => Submodule.subtype (p343_I R h2))) v = 0
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Fin.prod_univ_two, Submodule.subtype_apply, Submodule.subtype_apply]
      have hfin : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      have h01 : v 0 = v 1 := by
        rcases hfin i j hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · rw [hi, hj] at hv; exact hv
        · rw [hi, hj] at hv; exact hv.symm
      rw [h01]
      exact (v 1).2 }

theorem p343_BF_apply (R : Type) [CommRing R] (h2 : ∀ w : R, w + w = 0)
    (v : Fin 2 → ↥(p343_I R h2)) : p343_BF R h2 v = (v 0 : R) * (v 1 : R) := by
  change ((MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
    (fun _ => Submodule.subtype (p343_I R h2))) v = _
  rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two, Submodule.subtype_apply, Submodule.subtype_apply]

theorem p343_det2 {A : Type*} [CommRing A] (m : ℕ) (hm : m = 2) (M : Matrix (Fin m) (Fin m) A) :
    M.det = M (Fin.cast hm.symm 0) (Fin.cast hm.symm 0) * M (Fin.cast hm.symm 1) (Fin.cast hm.symm 1)
      - M (Fin.cast hm.symm 0) (Fin.cast hm.symm 1) * M (Fin.cast hm.symm 1) (Fin.cast hm.symm 0) := by
  subst hm
  exact Matrix.det_fin_two M

theorem p343_det0 {A : Type*} [CommRing A] (m : ℕ) (hm : m = 0) (M : Matrix (Fin m) (Fin m) A) :
    M.det = 1 := by
  subst hm
  exact Matrix.det_fin_zero

theorem p343_collapse (R : Type) [CommRing R] (h2 : ∀ w : R, w + w = 0)
    (G : Type) [AddCommGroup G] [Module R G] (a b c : ↥(p343_I R h2)) (g1 g2 : G) :
    (c : R) • (SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R a g1)
        * SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R b g2)
      - SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R a g2)
        * SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R b g1)) = 0 := by
  have e1 : (c : R) • (SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R a g1)
        * SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R b g2))
      = SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R c g1)
        * SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R ((a : R) • b) g2) := by
    rw [← smul_mul_assoc, ← map_smul, TensorProduct.smul_tmul', p343_swap R h2 a c,
      ← TensorProduct.smul_tmul', map_smul, smul_mul_assoc, ← mul_smul_comm, ← map_smul,
      TensorProduct.smul_tmul']
  have e2 : (c : R) • (SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R a g2)
        * SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R b g1))
      = SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R c g1)
        * SymmetricAlgebra.ι R (TensorProduct R ↥(p343_I R h2) G) (TensorProduct.tmul R ((a : R) • b) g2) := by
    rw [← mul_smul_comm, ← map_smul, TensorProduct.smul_tmul', p343_swap R h2 b c,
      ← TensorProduct.smul_tmul', map_smul, mul_smul_comm, ← smul_mul_assoc, ← map_smul,
      TensorProduct.smul_tmul', p343_swap R h2 a b, mul_comm]
  rw [smul_sub, e1, e2, sub_self]

def p343_tab {E : Type} (a b : E) : OMA.S_mo_279072.Tableau p343_shape E :=
  fun s => if (s.2 : ℕ) = 0 then a else b

theorem p343_tab0 {E : Type} (a b : E) : p343_tab a b ⟨0, Fin.cast p343_h0.symm 0⟩ = a := rfl

theorem p343_tab1 {E : Type} (a b : E) : p343_tab a b ⟨0, Fin.cast p343_h0.symm 1⟩ = b := rfl

theorem p343_kill (R : Type) [CommRing R] (h2 : ∀ w : R, w + w = 0)
    (G : Type) [AddCommGroup G] [Module R G] (a b c : ↥(p343_I R h2))
    (g : OMA.S_mo_279072.Tableau p343_shape G) :
    (c : R) • OMA.S_mo_279072.bidet R (p343_tab a b) g = 0 := by
  unfold OMA.S_mo_279072.bidet
  rw [Fin.prod_univ_two, p343_det2 _ p343_h0, p343_det0 _ p343_h1, mul_one]
  simp only [Matrix.of_apply]
  rw [p343_tab0, p343_tab1]
  exact p343_collapse R h2 G a b c _ _

theorem p343_detG (R : Type) [CommRing R] :
    Matrix.detRowAlternating (fun k : Fin 2 =>
      p343_tab (Pi.single 0 1 : Fin 2 → R) (Pi.single 1 1) ⟨0, Fin.cast p343_h0.symm k⟩) = 1 := by
  change Matrix.det (Matrix.of fun k : Fin 2 =>
      p343_tab (Pi.single 0 1 : Fin 2 → R) (Pi.single 1 1) ⟨0, Fin.cast p343_h0.symm k⟩) = 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [p343_tab0, p343_tab1, Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_mul, sub_zero, mul_one]

theorem p343_inj (R : Type) [CommRing R] (A : Type) [AddCommMonoid A] [Module R A]
    (X : Type) [AddCommMonoid X] [Module R X] (M : Submodule R (SymmetricAlgebra R X))
    (N : Submodule R ↥M) (e : A ≃ₗ[R] (↥M ⧸ N)) (r : R) (t : A) (v : SymmetricAlgebra R X)
    (hv : v ∈ M) (he : e t = N.mkQ ⟨v, hv⟩) (h0 : r • v = 0) : r • t = 0 := by
  have h1 : r • (⟨v, hv⟩ : ↥M) = 0 := Subtype.ext h0
  apply e.injective
  rw [map_smul, he, ← map_smul, h1, map_zero, map_zero]

noncomputable instance p343_cg (R : Type*) [CommRing R] {n : ℕ} (shape : Nat.Partition n)
    (E : Type*) [AddCommGroup E] [Module R E] :
    AddCommGroup (OMA.S_mo_279072.ColumnTensor R shape E) :=
  OMA.S_mo_279072.columnGroup R shape E

end Mo279072Corrected

open scoped TensorProduct in
open OMA.S_mo_279072 Mo279072Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279072.main) := by
  intro h
  obtain ⟨R, instR, x1, x2, x3, h2, h11, h22, h33, hne⟩ := p343_E3
  obtain ⟨a, ha⟩ : ∃ a : ↥(p343_I R h2), (a : R) = x2 := ⟨⟨x2, h22⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ↥(p343_I R h2), (b : R) = x3 := ⟨⟨x3, h33⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ↥(p343_I R h2), (c : R) = x1 := ⟨⟨x1, h11⟩, rfl⟩
  obtain ⟨e, he⟩ := h R ↥(p343_I R h2) (Fin 2 → R) 2 p343_shape
  obtain ⟨hx, hfg⟩ := he (p343_tab a b) (p343_tab (Pi.single 0 1) (Pi.single 1 1))
  obtain ⟨φ, hφ⟩ := p343_func R ↥(p343_I R h2) (p343_BF R h2)
  obtain ⟨γ, hγ⟩ := p343_func R (Fin 2 → R) Matrix.detRowAlternating
  have h4 : x1 • OMA.S_mo_279072.bidet R (p343_tab a b)
      (p343_tab (Pi.single 0 1 : Fin 2 → R) (Pi.single 1 1)) = 0 := by
    rw [← hc]
    exact p343_kill R h2 (Fin 2 → R) a b c _
  have h5 := p343_inj R _ _ _ _ e x1 _ _ hx hfg h4
  have h6 := congrArg (fun z => LinearMap.mul' R R (TensorProduct.map φ γ z)) h5
  simp only [map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, map_zero] at h6
  rw [hφ, hγ, p343_BF_apply, p343_tab0, p343_tab1, p343_detG, ha, hb, mul_one, smul_eq_mul] at h6
  exact hne h6
