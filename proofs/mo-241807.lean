import OMAStatements.S_mo_241807

import Mathlib

/-!
# MathOverflow 241807: determinant lines and the block swap, with the Koszul sign

The top exterior power of a permutation of coordinates is multiplication by its sign.
-/

namespace MO241807Corrected
open OMA.S_mo_241807

theorem p121_sign (n : ℕ) :
    (((Equiv.Perm.sign (swapComponents n) : ℤ) : ℂ)) = (-1 : ℂ) ^ (n * n) := by
  rw [swapComponents, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (h.mul_left n).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

theorem p121_key (n : ℕ) :
    detSwap n = (((Equiv.Perm.sign (swapComponents n) : ℤ) : ℂ)) • LinearMap.id := by
  apply exteriorPower.linearMap_ext
  apply Module.Basis.ext_alternating (Pi.basisFun ℂ (Fin 2 × Fin n))
  intro v hv
  have hbij : Function.Bijective v :=
    (Fintype.bijective_iff_injective_and_card v).2 ⟨hv, by simp only [Fintype.card_fin]⟩
  set ov := Equiv.ofBijective v hbij with hov
  set τ : Equiv.Perm (Fin (Fintype.card (Fin 2 × Fin n))) :=
    (ov.symm.symm.trans (swapComponents n).symm).trans ov.symm with hτ
  have hc : (LinearMap.funLeft ℂ ℂ (swapComponents n)) ∘ (fun i => Pi.basisFun ℂ _ (v i))
      = (fun i => Pi.basisFun ℂ _ (v i)) ∘ τ := by
    funext k j
    simp only [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply, hτ,
      Equiv.trans_apply, Equiv.symm_symm, hov, Equiv.ofBijective_apply,
      Equiv.ofBijective_apply_symm_apply, Pi.single_apply]
    congr 1
    exact propext (Equiv.eq_symm_apply (swapComponents n)).symm
  have hs : Equiv.Perm.sign τ = Equiv.Perm.sign (swapComponents n) := by
    rw [hτ, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_symm]
  simp only [LinearMap.compAlternatingMap_apply, detSwap, exteriorPower.map_apply_ιMulti,
    LinearMap.smul_apply, LinearMap.id_apply]
  rw [hc, AlternatingMap.map_perm, hs, Units.smul_def, Int.cast_smul_eq_zsmul]

theorem p121_line (I : Type) [Fintype I] : Module.finrank ℂ (DetLine I) = 1 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.choose_self]

end MO241807Corrected

open OMA.S_mo_241807 MO241807Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_241807.main := by
  intro n
  refine ⟨LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_tensorProduct, p121_line, p121_line]), fun x y => ?_⟩
  rw [p121_key, LinearMap.smul_apply, LinearMap.id_apply, p121_sign]
  congr 2
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 (p121_line (Fin n))
  obtain ⟨a, rfl⟩ := hv x
  obtain ⟨b, rfl⟩ := hv y
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]
