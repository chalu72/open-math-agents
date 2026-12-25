import OMAStatements.S_mo_383352

import Mathlib

/-!
# Part (a) of MathOverflow 383352: for G isomorphic to (ℚ, +) the target set is a subgroup of ℤ

`TargetSet A G` is the union over g ∈ G of the subgroups D(g) = {k : k·e₁ lies in the integer image of the
minimally scaled g⁻¹Ag}. For k₁ ∈ D(g₁), k₂ ∈ D(g₂) the proof constructs y ∈ G with k₁ + k₂ ∈ D(y).
- Local step (the idea of FelixGraeber's argument on pull request 122389): if g⁻¹y and its inverse are
  p-integral, the minimal scales of g and y differ by a p-adic unit, and conjugation carries a ℤ₍ₚ₎-solution of
  (t_g M_g) v = k·e₁ to one for y, because G fixes e₁.
- From the abstract isomorphism to p-adic control: G ≅ (ℚ, +) gives a common c with g₁ = c^a₁, g₂ = c^a₂ and
  roots of every order in G. From the 2-power roots, the identity χ_{h²}(x²) = ±χ_h(x)χ_h(−x) and Gauss's
  lemma, every element of G has an integral characteristic polynomial with constant term ±1. A pigeonhole
  argument in ℤ[x]/(χ_h) for a (p^m)!-th root h of c, p-power lifting and bounded denominators give E with
  c^k p-integral whenever p^E divides k.
- Gluing (again as in that argument): the Chinese remainder theorem gives y = c^z close to the better of
  g₁, g₂ at each bad prime, and a local-global lemma turns the local solutions into an integer one.
The hypotheses `IsNilpotent A`, `A.mulVec (Pi.single 0 1) = 0` and `IsAlgebraicSubgroup G` are not used.
-/

namespace Mo383352Corrected
open OMA.S_mo_383352

/-- The localisation of the integers at the prime `p`, as a subring of the rationals. -/
def p341_R (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' := by
    intro a b ha hb h
    exact (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by
    show ¬ p ∣ (1 : ℚ).den
    rw [Rat.den_one]
    exact hp.one_lt.ne' ∘ Nat.dvd_one.mp
  add_mem' := by
    intro a b ha hb h
    exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by
    show ¬ p ∣ (0 : ℚ).den
    rw [Rat.den_zero]
    exact hp.one_lt.ne' ∘ Nat.dvd_one.mp
  neg_mem' := by
    intro a ha
    show ¬ p ∣ (-a).den
    rw [Rat.den_neg_eq_den]
    exact ha

theorem p341_R_mem (p : ℕ) (hp : p.Prime) (q : ℚ) : q ∈ p341_R p hp ↔ ¬ p ∣ q.den := Iff.rfl

theorem p341_R_div (p : ℕ) (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    (a / b : ℚ) ∈ p341_R p hp := by
  rw [p341_R_mem]
  intro h
  apply hb
  have h1 : ((Rat.divInt a b).den : ℤ) ∣ b := Rat.den_dvd a b
  rw [Rat.divInt_eq_div] at h1
  exact (Int.natCast_dvd_natCast.mpr h).trans h1

theorem p341_R_inv (p : ℕ) (hp : p.Prime) (q : ℚ) (hq : q ∉ p341_R p hp) :
    q⁻¹ / p ∈ p341_R p hp := by
  rw [p341_R_mem, not_not] at hq
  obtain ⟨c, hc⟩ := hq
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro h
    have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp h
    have h2 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 ⟨c, hc⟩
    have h3 : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
    rw [h3] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hq0 : q.num ≠ 0 := by
    intro h
    exact hnum (h ▸ dvd_zero _)
  have e : q⁻¹ / p = ((c : ℤ) : ℚ) / ((q.num : ℤ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hn0 : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq0
    have hd : (q.den : ℚ) = (p : ℚ) * (c : ℚ) := by rw [hc]; push_cast; ring
    have hc0 : (c : ℚ) ≠ 0 := by
      intro h0
      have : (q.den : ℚ) = 0 := by rw [hd, h0, mul_zero]
      exact (Nat.cast_ne_zero.mpr q.den_nz) this
    calc q⁻¹ / p = ((q.num : ℚ) / (q.den : ℚ))⁻¹ / p := by rw [Rat.num_div_den]
      _ = ((c : ℤ) : ℚ) / ((q.num : ℤ) : ℚ) := by
        rw [hd]
        push_cast
        field_simp
  rw [e]
  exact p341_R_div p hp _ _ hnum

theorem p341_int_of_forall_R (q : ℚ) (h : ∀ (p : ℕ) (hp : p.Prime), q ∈ p341_R p hp) :
    ∃ z : ℤ, q = z := by
  have h1 : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp hpd
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp h1).symm⟩

theorem p341_mul_mem {m : ℕ} (R : Subring ℚ) (X Y : Matrix (Fin m) (Fin m) ℚ)
    (hX : ∀ i j, X i j ∈ R) (hY : ∀ i j, Y i j ∈ R) : ∀ i j, (X * Y) i j ∈ R := by
  intro i j
  rw [Matrix.mul_apply]
  exact Subring.sum_mem R (fun k _ => R.mul_mem (hX i k) (hY k j))

theorem p341_mulVec_mem {m : ℕ} (R : Subring ℚ) (X : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hX : ∀ i j, X i j ∈ R) (hv : ∀ i, v i ∈ R) : ∀ i, X.mulVec v i ∈ R := by
  intro i
  show (∑ j, X i j * v j) ∈ R
  exact Subring.sum_mem R (fun k _ => R.mul_mem (hX i k) (hv k))

theorem p341_maps_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    OMA.S_mo_383352.MapsIntToInt M ↔ ∀ i j, ∃ z : ℤ, M i j = z := by
  constructor
  · intro h i j
    obtain ⟨w, hw⟩ := h (Pi.single j 1)
    refine ⟨w i, ?_⟩
    have h2 := congrFun hw i
    rw [← h2]
    have e : (fun i => (((Pi.single j (1 : ℤ) : Fin m → ℤ) i : ℤ) : ℚ)) = Pi.single j (1 : ℚ) := by
      funext k
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs
      · rw [Int.cast_one]
      · rw [Int.cast_zero]
    rw [e, Matrix.mulVec_single_one]
    rfl
  · intro h v
    choose z hz using h
    refine ⟨fun i => ∑ j, z i j * v j, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, hz]
    push_cast
    rfl

theorem p341_exists_den {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, (X i j).den ∣ d := by
  refine ⟨∏ i, ∏ j, (X i j).den, ?_, ?_⟩
  · exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (X i j).den_pos))
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (X i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (X i j).den) (Finset.mem_univ i))

theorem p341_den_mul (q : ℚ) (d : ℕ) (h : q.den ∣ d) : ∃ z : ℤ, (d : ℚ) * q = z := by
  obtain ⟨c, hc⟩ := h
  refine ⟨q.num * c, ?_⟩
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.den : ℚ) * q = q.num := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num q
  rw [hc]
  push_cast
  rw [mul_right_comm, hq]

theorem p341_exists_minscale {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (hM : M ≠ 0) :
    ∃ t, OMA.S_mo_383352.IsMinScale M t := by
  classical
  have hab : ∃ a b, M a b ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hM
    ext i j
    exact hcon i j
  obtain ⟨a, b, hab⟩ := hab
  obtain ⟨d, hd, hdd⟩ := p341_exists_den M
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdM : OMA.S_mo_383352.MapsIntToInt ((d : ℚ) • M) := by
    rw [p341_maps_iff]
    intro i j
    obtain ⟨z, hz⟩ := p341_den_mul (M i j) d (hdd i j)
    exact ⟨z, by rw [Matrix.smul_apply, smul_eq_mul, hz]⟩
  have hex : ∃ k : ℕ, ∃ s : ℚ, s ≠ 0 ∧ OMA.S_mo_383352.MapsIntToInt (s • M) ∧
      ∃ z : ℤ, s * M a b = z ∧ z.natAbs = k := by
    obtain ⟨z, hz⟩ := (p341_maps_iff _).mp hdM a b
    rw [Matrix.smul_apply, smul_eq_mul] at hz
    exact ⟨z.natAbs, d, hd0, hdM, z, hz, rfl⟩
  obtain ⟨t, ht0, htM, z, hz, hzk⟩ := Nat.find_spec hex
  refine ⟨t, ht0, htM, ?_⟩
  intro s hs0 hsM
  obtain ⟨z', hz'⟩ := (p341_maps_iff _).mp hsM a b
  rw [Matrix.smul_apply, smul_eq_mul] at hz'
  have hmin : Nat.find hex ≤ z'.natAbs := Nat.find_min' hex ⟨s, hs0, hsM, z', hz', rfl⟩
  rw [← hzk] at hmin
  have h1 : |(z : ℚ)| ≤ |(z' : ℚ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast hmin
  rw [← hz, ← hz', abs_mul, abs_mul] at h1
  exact le_of_mul_le_mul_right h1 (abs_pos.mpr hab)

theorem p341_cast_comb {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (α β : ℤ) (v w : Fin m → ℤ) :
    M.mulVec (fun i => ((α * v i + β * w i : ℤ) : ℚ)) =
      (α : ℚ) • M.mulVec (fun i => (v i : ℚ)) + (β : ℚ) • M.mulVec (fun i => (w i : ℚ)) := by
  have e : (fun i => ((α * v i + β * w i : ℤ) : ℚ)) =
      (α : ℚ) • (fun i => (v i : ℚ)) + (β : ℚ) • (fun i => (w i : ℚ)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem p341_local_global {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (x : Fin m → ℚ)
    (h : ∀ (p : ℕ) (hp : p.Prime), ∃ v : Fin m → ℚ, (∀ i, v i ∈ p341_R p hp) ∧ M.mulVec v = x) :
    ∃ v : Fin m → ℤ, M.mulVec (fun i => (v i : ℚ)) = x := by
  classical
  have hloc : ∀ (p : ℕ) (hp : p.Prime), ∃ a : ℕ, 0 < a ∧ ¬ p ∣ a ∧
      ∃ v : Fin m → ℤ, M.mulVec (fun i => (v i : ℚ)) = (a : ℚ) • x := by
    intro p hp
    obtain ⟨v, hv, hvx⟩ := h p hp
    refine ⟨∏ i, (v i).den, Finset.prod_pos (fun i _ => (v i).den_pos), ?_, ?_⟩
    · intro hdvd
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hdvd
      exact hv i hi
    · have hz : ∀ i, ∃ z : ℤ, ((∏ i, (v i).den : ℕ) : ℚ) * v i = z := fun i =>
        p341_den_mul (v i) _ (Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i))
      choose z hz using hz
      refine ⟨z, ?_⟩
      have e : (fun i => (z i : ℚ)) = ((∏ i, (v i).den : ℕ) : ℚ) • v := by
        funext i
        rw [Pi.smul_apply, smul_eq_mul, hz]
      rw [e, Matrix.mulVec_smul, hvx]
  have hex : ∃ a : ℕ, 0 < a ∧ ∃ v : Fin m → ℤ, M.mulVec (fun i => (v i : ℚ)) = (a : ℚ) • x := by
    obtain ⟨a, ha, _, hv⟩ := hloc 2 Nat.prime_two
    exact ⟨a, ha, hv⟩
  obtain ⟨h0pos, v0, hv0⟩ := Nat.find_spec hex
  have hone : Nat.find hex = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hpd
    obtain ⟨a, ha, hpa, va, hva⟩ := hloc p hp
    have hg : 0 < Nat.gcd (Nat.find hex) a := Nat.gcd_pos_of_pos_right _ ha
    have hmem : ∃ v : Fin m → ℤ,
        M.mulVec (fun i => (v i : ℚ)) = ((Nat.gcd (Nat.find hex) a : ℕ) : ℚ) • x := by
      refine ⟨fun i => Nat.gcdA (Nat.find hex) a * v0 i + Nat.gcdB (Nat.find hex) a * va i, ?_⟩
      rw [p341_cast_comb, hv0, hva, smul_smul, smul_smul, ← add_smul]
      congr 1
      have hb := Nat.gcd_eq_gcd_ab (Nat.find hex) a
      have hb' : ((Nat.gcd (Nat.find hex) a : ℕ) : ℚ) =
          (Nat.find hex : ℚ) * (Nat.gcdA (Nat.find hex) a : ℚ) +
          (a : ℚ) * (Nat.gcdB (Nat.find hex) a : ℚ) := by
        exact_mod_cast hb
      rw [hb']
      ring
    have hle : Nat.find hex ≤ Nat.gcd (Nat.find hex) a := Nat.find_min' hex ⟨hg, hmem⟩
    have hdvd : Nat.gcd (Nat.find hex) a ∣ Nat.find hex := Nat.gcd_dvd_left _ _
    have heq : Nat.gcd (Nat.find hex) a = Nat.find hex :=
      le_antisymm (Nat.le_of_dvd h0pos hdvd) hle
    have : Nat.find hex ∣ a := heq ▸ Nat.gcd_dvd_right _ _
    exact hpa (hpd.trans this)
  refine ⟨v0, ?_⟩
  rw [hv0, hone, Nat.cast_one, one_smul]

theorem p341_transfer {n : ℕ} (p : ℕ) (hp : p.Prime)
    (Mg My W W' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hWW : W * W' = 1) (hMy : My = W' * Mg * W)
    (hfix : W'.mulVec (Pi.single 0 1) = Pi.single 0 1)
    (hW : ∀ i j, W i j ∈ p341_R p hp) (hW' : ∀ i j, W' i j ∈ p341_R p hp)
    (tg ty : ℚ) (hg : OMA.S_mo_383352.IsMinScale Mg tg) (hy : OMA.S_mo_383352.IsMinScale My ty)
    (k : ℚ) (v : Fin (n + 1) → ℚ) (hv : ∀ i, v i ∈ p341_R p hp)
    (hvk : (tg • Mg).mulVec v = Pi.single 0 k) :
    ∃ v' : Fin (n + 1) → ℚ, (∀ i, v' i ∈ p341_R p hp) ∧ (ty • My).mulVec v' = Pi.single 0 k := by
  obtain ⟨hg0, hgM, _⟩ := hg
  obtain ⟨hy0, hyM, hymin⟩ := hy
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hr : tg / ty ∈ p341_R p hp := by
    by_contra hcon
    have hρ := p341_R_inv p hp _ hcon
    have hint : OMA.S_mo_383352.MapsIntToInt ((ty / p) • My) := by
      rw [p341_maps_iff]
      intro i j
      apply p341_int_of_forall_R
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        have e : ((ty / (q : ℚ)) • My) i j = (tg / ty)⁻¹ / q * (W' * (tg • Mg) * W) i j := by
          rw [hMy, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
            smul_eq_mul, smul_eq_mul]
          field_simp
        rw [e]
        refine (p341_R q hq).mul_mem hρ ?_
        refine p341_mul_mem _ _ _ (p341_mul_mem _ _ _ hW' ?_) hW i j
        intro i' j'
        obtain ⟨z, hz⟩ := (p341_maps_iff _).mp hgM i' j'
        rw [hz]
        exact intCast_mem _ z
      · obtain ⟨z, hz⟩ := (p341_maps_iff _).mp hyM i j
        have e : ((ty / (p : ℚ)) • My) i j = (z : ℚ) / ((p : ℤ) : ℚ) := by
          rw [← hz, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
          push_cast
          ring
        rw [e]
        apply p341_R_div
        intro hdvd
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hdvd))
    have hle := hymin (ty / p) (div_ne_zero hy0 hp0) hint
    rw [abs_div, Nat.abs_cast] at hle
    have hlt : |ty| / (p : ℚ) < |ty| :=
      div_lt_self (abs_pos.mpr hy0) (by exact_mod_cast hp.one_lt)
    exact absurd hle (not_le.mpr hlt)
  refine ⟨(tg / ty) • W'.mulVec v, ?_, ?_⟩
  · intro i
    rw [Pi.smul_apply, smul_eq_mul]
    exact (p341_R p hp).mul_mem hr (p341_mulVec_mem _ _ _ hW' hv i)
  · have e1 : (ty • My).mulVec ((tg / ty) • W'.mulVec v) = W'.mulVec ((tg • Mg).mulVec v) := by
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hMy, Matrix.mul_assoc,
        Matrix.mul_assoc, hWW, Matrix.mul_one]
      congr 1
      field_simp
    rw [e1, hvk]
    have e2 : (Pi.single 0 k : Fin (n + 1) → ℚ) = k • Pi.single 0 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e2, Matrix.mulVec_smul, hfix]

theorem p341_map_charmatrix {m : ℕ} (h : Matrix (Fin m) (Fin m) ℚ)
    (φ : Polynomial ℚ →+* Polynomial ℚ) (hφ : ∀ a, φ (Polynomial.C a) = Polynomial.C a) :
    φ.mapMatrix (Matrix.charmatrix h) =
      Matrix.scalar (Fin m) (φ Polynomial.X) - h.map Polynomial.C := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub, hφ,
    Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs
  · rfl
  · rw [map_zero]

theorem p341_charpoly_sq {m : ℕ} (h : Matrix (Fin m) (Fin m) ℚ) :
    h.charpoly.comp (-Polynomial.X) * h.charpoly =
      (-1) ^ m * Polynomial.expand ℚ 2 (h * h).charpoly := by
  have h1 : h.charpoly.comp (-Polynomial.X) =
      Matrix.det (Matrix.scalar (Fin m) (-Polynomial.X : Polynomial ℚ) - h.map Polynomial.C) := by
    have := p341_map_charmatrix h (Polynomial.compRingHom (-Polynomial.X))
      (fun a => Polynomial.C_comp)
    rw [Polynomial.coe_compRingHom_apply, Polynomial.X_comp] at this
    rw [← this, ← RingHom.map_det]
    rfl
  have h2 : h.charpoly =
      Matrix.det (Matrix.scalar (Fin m) (Polynomial.X : Polynomial ℚ) - h.map Polynomial.C) := by
    have := p341_map_charmatrix h (RingHom.id _) (fun a => rfl)
    rw [RingHom.id_apply] at this
    rw [← this, ← RingHom.map_det]
    rfl
  have h3 : Polynomial.expand ℚ 2 (h * h).charpoly =
      Matrix.det (Matrix.scalar (Fin m) (Polynomial.X ^ 2 : Polynomial ℚ) -
        (h * h).map Polynomial.C) := by
    have := p341_map_charmatrix (h * h) (Polynomial.expand ℚ 2 : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ)
      (fun a => Polynomial.expand_C 2 a)
    rw [RingHom.coe_coe, Polynomial.expand_X] at this
    rw [← this, ← RingHom.map_det]
    rfl
  rw [h1, h2, h3, ← Matrix.det_mul]
  have hcomm : Matrix.scalar (Fin m) (Polynomial.X : Polynomial ℚ) * h.map Polynomial.C =
      h.map Polynomial.C * Matrix.scalar (Fin m) (Polynomial.X : Polynomial ℚ) :=
    (Matrix.scalar_commute _ (fun r' => Commute.all _ r') _).eq
  have e : (Matrix.scalar (Fin m) (-Polynomial.X : Polynomial ℚ) - h.map Polynomial.C) *
      (Matrix.scalar (Fin m) (Polynomial.X : Polynomial ℚ) - h.map Polynomial.C) =
      -(Matrix.scalar (Fin m) (Polynomial.X ^ 2 : Polynomial ℚ) - (h * h).map Polynomial.C) := by
    rw [map_neg, map_pow, Matrix.map_mul, sq]
    rw [neg_sub_left, neg_mul, mul_sub, add_mul, add_mul, hcomm]
    abel
  rw [e, Matrix.det_neg, Fintype.card_fin]

theorem p341_exists_prim (q : Polynomial ℚ) (hq : q.Monic) :
    ∃ F : Polynomial ℤ, F.IsPrimitive ∧
      F.map (Int.castRingHom ℚ) = Polynomial.C (F.leadingCoeff : ℚ) * q := by
  obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have hb0' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb0)
  set F₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q with hF₀
  have hsplit := Polynomial.eq_C_content_mul_primPart F₀
  have hmap : Polynomial.C (F₀.content : ℚ) * F₀.primPart.map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * q := by
    have h1 : F₀.map (Int.castRingHom ℚ) = Polynomial.C (b : ℚ) * q := by
      have h2 : F₀.map (algebraMap ℤ ℚ) = b • q := hb
      rw [zsmul_eq_mul, ← Polynomial.C_eq_intCast] at h2
      exact h2
    rw [← h1]
    conv_rhs => rw [hsplit]
    rw [Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hc0 : (F₀.content : ℚ) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.C_0, zero_mul] at hmap
    have : Polynomial.C (b : ℚ) * q = 0 := hmap.symm
    rcases mul_eq_zero.mp this with h | h
    · exact hb0' (Polynomial.C_eq_zero.mp h)
    · exact hq.ne_zero h
  have hmap2 : F₀.primPart.map (Int.castRingHom ℚ) =
      Polynomial.C ((b : ℚ) / (F₀.content : ℚ)) * q := by
    have h3 : Polynomial.C ((b : ℚ) / (F₀.content : ℚ)) * q =
        Polynomial.C ((F₀.content : ℚ))⁻¹ * (Polynomial.C (b : ℚ) * q) := by
      rw [← mul_assoc, ← Polynomial.C_mul]
      congr 2
      field_simp
    rw [h3, ← hmap, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_mul]
  refine ⟨F₀.primPart, Polynomial.isPrimitive_primPart F₀, ?_⟩
  have hl : (F₀.primPart.leadingCoeff : ℚ) = (b : ℚ) / (F₀.content : ℚ) := by
    have h4 := congrArg Polynomial.leadingCoeff hmap2
    rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ)),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq.leadingCoeff, mul_one] at h4
    exact h4
  rw [hl]
  exact hmap2

theorem p341_C_dvd (a b : ℚ) (hb : b ≠ 0) (W : Polynomial ℚ) :
    Polynomial.C b * W ∣ Polynomial.C a * W := by
  refine ⟨Polynomial.C (a / b), ?_⟩
  rw [mul_right_comm, ← Polynomial.C_mul]
  congr 2
  field_simp

theorem p341_sq {m : ℕ} (h : Matrix (Fin m) (Fin m) ℚ) (F₁ F₂ : Polynomial ℤ)
    (h₁ : F₁.IsPrimitive) (h₂ : F₂.IsPrimitive)
    (e₁ : F₁.map (Int.castRingHom ℚ) = Polynomial.C (F₁.leadingCoeff : ℚ) * h.charpoly)
    (e₂ : F₂.map (Int.castRingHom ℚ) = Polynomial.C (F₂.leadingCoeff : ℚ) * (h * h).charpoly) :
    F₂.leadingCoeff.natAbs = F₁.leadingCoeff.natAbs ^ 2 := by
  have hl1 : (F₁.leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr h₁.ne_zero)
  have hl2 : (F₂.leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr h₂.ne_zero)
  have hcomp : (F₁.comp (-Polynomial.X)).IsPrimitive := by
    intro r hr
    apply h₁ r
    have h3 := map_dvd (Polynomial.compRingHom (-Polynomial.X : Polynomial ℤ)) hr
    rw [Polynomial.coe_compRingHom_apply, Polynomial.coe_compRingHom_apply, Polynomial.C_comp,
      Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
      Polynomial.comp_X] at h3
    exact h3
  have hU : (Polynomial.expand ℤ 2 F₂).IsPrimitive := by
    intro r hr
    apply h₂ r
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr ⊢
    intro i
    have h3 := hr (i * 2)
    rwa [Polynomial.coeff_expand_mul (by norm_num)] at h3
  have hV : (F₁.comp (-Polynomial.X) * F₁).IsPrimitive := hcomp.mul h₁
  have mU : (Polynomial.expand ℤ 2 F₂).map (Int.castRingHom ℚ) =
      Polynomial.C (F₂.leadingCoeff : ℚ) * Polynomial.expand ℚ 2 (h * h).charpoly := by
    rw [Polynomial.map_expand, e₂, map_mul, Polynomial.expand_C]
  have mV : (F₁.comp (-Polynomial.X) * F₁).map (Int.castRingHom ℚ) =
      Polynomial.C ((F₁.leadingCoeff : ℚ) * (F₁.leadingCoeff : ℚ) * (-1) ^ m) *
        Polynomial.expand ℚ 2 (h * h).charpoly := by
    rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, e₁,
      Polynomial.mul_comp, Polynomial.C_comp]
    have := p341_charpoly_sq h
    calc Polynomial.C (F₁.leadingCoeff : ℚ) * h.charpoly.comp (-Polynomial.X) *
          (Polynomial.C (F₁.leadingCoeff : ℚ) * h.charpoly)
        = Polynomial.C (F₁.leadingCoeff : ℚ) * Polynomial.C (F₁.leadingCoeff : ℚ) *
          (h.charpoly.comp (-Polynomial.X) * h.charpoly) := by ring
      _ = _ := by
        rw [this, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg,
          Polynomial.C_1]
        ring
  have hne : (F₁.leadingCoeff : ℚ) * (F₁.leadingCoeff : ℚ) * (-1) ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero hl1 hl1) (pow_ne_zero _ (by norm_num))
  have d1 : Polynomial.expand ℤ 2 F₂ ∣ F₁.comp (-Polynomial.X) * F₁ := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hU, mU, mV]
    exact p341_C_dvd _ _ hl2 _
  have d2 : F₁.comp (-Polynomial.X) * F₁ ∣ Polynomial.expand ℤ 2 F₂ := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hV, mU, mV]
    exact p341_C_dvd _ _ hne _
  have l1 : (Polynomial.expand ℤ 2 F₂).leadingCoeff ∣ (F₁.comp (-Polynomial.X) * F₁).leadingCoeff := by
    obtain ⟨W, hW⟩ := d1
    exact ⟨W.leadingCoeff, (congrArg Polynomial.leadingCoeff hW).trans (Polynomial.leadingCoeff_mul _ _)⟩
  have l2 : (F₁.comp (-Polynomial.X) * F₁).leadingCoeff ∣ (Polynomial.expand ℤ 2 F₂).leadingCoeff := by
    obtain ⟨W, hW⟩ := d2
    exact ⟨W.leadingCoeff, (congrArg Polynomial.leadingCoeff hW).trans (Polynomial.leadingCoeff_mul _ _)⟩
  have hXn : (-Polynomial.X : Polynomial ℤ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    exact one_ne_zero
  rw [Polynomial.leadingCoeff_expand (by norm_num), Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_comp hXn, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X] at l1 l2
  have := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr l1) (Int.natAbs_dvd_natAbs.mpr l2)
  rw [this, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, mul_one, sq]

theorem p341_K1_aux {m : ℕ} : ∀ (j : ℕ) (h : Matrix (Fin m) (Fin m) ℚ) (F : Polynomial ℤ),
    F.IsPrimitive →
    F.map (Int.castRingHom ℚ) = Polynomial.C (F.leadingCoeff : ℚ) * (h ^ (2 ^ j)).charpoly →
    ∃ F₁ : Polynomial ℤ, F₁.IsPrimitive ∧
      F₁.map (Int.castRingHom ℚ) = Polynomial.C (F₁.leadingCoeff : ℚ) * h.charpoly ∧
      F.leadingCoeff.natAbs = F₁.leadingCoeff.natAbs ^ (2 ^ j) := by
  intro j
  induction j with
  | zero =>
    intro h F hF e
    rw [pow_zero, pow_one] at e
    exact ⟨F, hF, e, by rw [pow_zero, pow_one]⟩
  | succ j ih =>
    intro h F hF e
    have e' : h ^ (2 ^ (j + 1)) = (h * h) ^ (2 ^ j) := by
      rw [pow_succ, mul_comm, pow_mul, sq]
    rw [e'] at e
    obtain ⟨F₁, hF₁, e₁⟩ := p341_exists_prim h.charpoly (Matrix.charpoly_monic _)
    obtain ⟨F₃, hF₃, e₃, n₃⟩ := ih (h * h) F hF e
    refine ⟨F₁, hF₁, e₁, ?_⟩
    rw [n₃, p341_sq h F₁ F₃ hF₁ hF₃ e₁ e₃, ← pow_mul, pow_succ, mul_comm]

theorem p341_K1 {m : ℕ} (g : Matrix (Fin m) (Fin m) ℚ)
    (hroots : ∀ j : ℕ, ∃ h : Matrix (Fin m) (Fin m) ℚ, h ^ (2 ^ j) = g) :
    ∃ F : Polynomial ℤ, F.map (Int.castRingHom ℚ) = g.charpoly := by
  obtain ⟨F, hF, e⟩ := p341_exists_prim g.charpoly (Matrix.charpoly_monic _)
  obtain ⟨h, hh⟩ := hroots F.leadingCoeff.natAbs
  rw [← hh] at e
  obtain ⟨F₁, hF₁, _, hn⟩ := p341_K1_aux _ h F hF e
  rw [hh] at e
  have hb : F₁.leadingCoeff.natAbs = 1 := by
    by_contra hne
    have hb0 : F₁.leadingCoeff.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF₁.ne_zero)
    have h2 : 2 ≤ F₁.leadingCoeff.natAbs := by omega
    have h3 : 2 ^ (2 ^ F.leadingCoeff.natAbs) ≤
        F₁.leadingCoeff.natAbs ^ (2 ^ F.leadingCoeff.natAbs) := Nat.pow_le_pow_left h2 _
    have h4 : F.leadingCoeff.natAbs < 2 ^ F.leadingCoeff.natAbs := Nat.lt_two_pow_self
    have h5 : 2 ^ F.leadingCoeff.natAbs < 2 ^ (2 ^ F.leadingCoeff.natAbs) := Nat.lt_two_pow_self
    rw [← hn] at h3
    exact absurd (lt_of_lt_of_le (h4.trans h5) h3) (lt_irrefl _)
  rw [hb, one_pow] at hn
  rcases Int.natAbs_eq F.leadingCoeff with hl | hl
  · refine ⟨F, ?_⟩
    rw [e, hl, hn, Nat.cast_one, Int.cast_one, Polynomial.C_1, one_mul]
  · refine ⟨-F, ?_⟩
    rw [Polynomial.map_neg, e, hl, hn, Nat.cast_one, Int.cast_neg, Int.cast_one, Polynomial.C_neg,
      Polynomial.C_1, neg_one_mul, neg_neg]

theorem p341_K34 (f : Polynomial ℤ) (hf : f.Monic) (u : ℤ) (hu : f.coeff 0 = u) (huu : u * u = 1)
    (p : ℕ) (hp : p.Prime) (j n : ℕ) :
    ∃ r : Polynomial ℤ, f ∣ Polynomial.X ^ ((p ^ f.natDegree).factorial * p ^ j * n) - 1 -
      Polynomial.C ((p : ℤ) ^ (j + 1)) * r := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hCp : AdjoinRoot.mk f (Polynomial.C (p : ℤ)) = (p : AdjoinRoot f) := by
    rw [show (Polynomial.C (p : ℤ) : Polynomial ℤ) = ((p : ℕ) : Polynomial ℤ) from
      map_natCast Polynomial.C p, map_natCast]
  obtain ⟨y, hxy⟩ : ∃ y : AdjoinRoot f, AdjoinRoot.mk f Polynomial.X * y = 1 := by
    refine ⟨AdjoinRoot.mk f (-Polynomial.C u * f.divX), ?_⟩
    rw [← map_mul, ← map_one (AdjoinRoot.mk f), AdjoinRoot.mk_eq_mk]
    refine ⟨-Polynomial.C u, ?_⟩
    have h1 := Polynomial.divX_mul_X_add f
    rw [hu] at h1
    have h2 : (Polynomial.C u * Polynomial.C u : Polynomial ℤ) = 1 := by
      rw [← Polynomial.C_mul, huu, Polynomial.C_1]
    calc Polynomial.X * (-Polynomial.C u * f.divX) - 1
        = -Polynomial.C u * (f.divX * Polynomial.X + Polynomial.C u) +
          (Polynomial.C u * Polynomial.C u - 1) := by ring
      _ = f * -Polynomial.C u := by rw [h1, h2]; ring
  have hmod : ∀ a : ℕ, AdjoinRoot.mk f (Polynomial.X ^ a %ₘ f) = AdjoinRoot.mk f Polynomial.X ^ a := by
    intro a
    rw [← map_pow, AdjoinRoot.mk_eq_mk]
    refine ⟨-(Polynomial.X ^ a /ₘ f), ?_⟩
    have := Polynomial.modByMonic_add_div (Polynomial.X ^ a) f
    rw [mul_neg, ← sub_eq_iff_eq_add.mpr this.symm]
    ring
  have hdiv : ∀ a b : ℕ, (∀ s : Fin f.natDegree,
      (((Polynomial.X ^ a %ₘ f).coeff s : ℤ) : ZMod p) = ((Polynomial.X ^ b %ₘ f).coeff s : ℤ)) →
      (p : AdjoinRoot f) ∣ AdjoinRoot.mk f Polynomial.X ^ b - AdjoinRoot.mk f Polynomial.X ^ a := by
    intro a b hab
    have hC : Polynomial.C (p : ℤ) ∣ Polynomial.X ^ b %ₘ f - Polynomial.X ^ a %ₘ f := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro s
      rw [Polynomial.coeff_sub]
      by_cases hs : s < f.natDegree
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (hab ⟨s, hs⟩)
      · have hdeg : ∀ a : ℕ, (Polynomial.X ^ a %ₘ f).coeff s = 0 := by
          intro a
          apply Polynomial.coeff_eq_zero_of_degree_lt
          refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hf) ?_
          rw [Polynomial.degree_eq_natDegree hf.ne_zero]
          exact_mod_cast not_lt.mp hs
        rw [hdeg, hdeg, sub_zero]
        exact dvd_zero _
    obtain ⟨D, hD⟩ := hC
    refine ⟨AdjoinRoot.mk f D, ?_⟩
    rw [← hmod, ← hmod, ← map_sub, hD, map_mul, hCp]
  have hstep : ∀ a b : ℕ, a < b →
      (p : AdjoinRoot f) ∣ AdjoinRoot.mk f Polynomial.X ^ b - AdjoinRoot.mk f Polynomial.X ^ a →
      (p : AdjoinRoot f) ∣ AdjoinRoot.mk f Polynomial.X ^ (b - a) - 1 := by
    intro a b hlt hd
    have hb : AdjoinRoot.mk f Polynomial.X ^ b =
        AdjoinRoot.mk f Polynomial.X ^ a * AdjoinRoot.mk f Polynomial.X ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have hyx : y ^ a * AdjoinRoot.mk f Polynomial.X ^ a = 1 := by
      rw [← mul_pow, mul_comm, hxy, one_pow]
    have e : AdjoinRoot.mk f Polynomial.X ^ (b - a) - 1 =
        y ^ a * (AdjoinRoot.mk f Polynomial.X ^ b - AdjoinRoot.mk f Polynomial.X ^ a) := by
      rw [hb]
      calc AdjoinRoot.mk f Polynomial.X ^ (b - a) - 1
          = (y ^ a * AdjoinRoot.mk f Polynomial.X ^ a) *
            (AdjoinRoot.mk f Polynomial.X ^ (b - a) - 1) := by rw [hyx, one_mul]
        _ = _ := by ring
    rw [e]
    exact Dvd.dvd.mul_left hd _
  have hR0 : ∃ R0 : ℕ, 0 < R0 ∧ R0 ≤ p ^ f.natDegree ∧
      (p : AdjoinRoot f) ∣ AdjoinRoot.mk f Polynomial.X ^ R0 - 1 := by
    have hcard : Fintype.card (Fin f.natDegree → ZMod p) <
        Fintype.card (Fin (p ^ f.natDegree + 1)) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      exact Nat.lt_succ_self _
    obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun (i : Fin (p ^ f.natDegree + 1)) (s : Fin f.natDegree) =>
        (((Polynomial.X ^ (i : ℕ) %ₘ f).coeff s : ℤ) : ZMod p)) hcard
    have hi := Nat.lt_succ_iff.mp i.isLt
    have hi' := Nat.lt_succ_iff.mp i'.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i' - i, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans hi',
        hstep _ _ hlt (hdiv _ _ (fun s => congrFun heq s))⟩
    · exact ⟨i - i', Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans hi,
        hstep _ _ hlt (hdiv _ _ (fun s => (congrFun heq s).symm))⟩
  obtain ⟨R0, hR0pos, hR0le, hR0d⟩ := hR0
  obtain ⟨e, he⟩ := Nat.dvd_factorial hR0pos hR0le
  have hR : (p : AdjoinRoot f) ∣ AdjoinRoot.mk f Polynomial.X ^ (p ^ f.natDegree).factorial - 1 := by
    have h1 := sub_dvd_pow_sub_pow (AdjoinRoot.mk f Polynomial.X ^ R0) 1 e
    rw [one_pow, ← pow_mul, ← he] at h1
    exact hR0d.trans h1
  have h2 := dvd_sub_pow_of_dvd_sub hR j
  rw [one_pow, ← pow_mul] at h2
  have h3 := sub_dvd_pow_sub_pow
    ((AdjoinRoot.mk f Polynomial.X ^ (p ^ f.natDegree).factorial) ^ p ^ j) 1 n
  rw [one_pow, ← pow_mul, ← pow_mul] at h3
  obtain ⟨a, ha⟩ := h2.trans h3
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective a
  refine ⟨r, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_sub, map_mul, map_pow, map_one, Polynomial.C_pow,
    map_pow, hCp, ha, sub_self]

theorem p341_K5 {m : ℕ} (h : Matrix (Fin m) (Fin m) ℚ) (f : Polynomial ℤ) (hf : f.Monic)
    (hfh : Polynomial.aeval h f = 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ r : Polynomial ℤ, ∀ i j,
      ∃ z : ℤ, (d : ℚ) * (Polynomial.aeval h r) i j = z := by
  have hex : ∀ s : ℕ, ∃ ds : ℕ, 0 < ds ∧ ∀ i j, ((h ^ s) i j).den ∣ ds :=
    fun s => p341_exists_den (h ^ s)
  choose ds hds0 hds using hex
  refine ⟨∏ s ∈ Finset.range (f.natDegree + 1), ds s, Finset.prod_pos (fun s _ => hds0 s), ?_⟩
  intro r i j
  have e1 : Polynomial.aeval h r = Polynomial.aeval h (r %ₘ f) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div r f]
    rw [map_add, map_mul, hfh, zero_mul, add_zero]
  have e2 := Polynomial.aeval_eq_sum_range'
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le r hf)) h
  rw [e1, e2, Matrix.sum_apply, Finset.mul_sum]
  have hmem : ∀ s ∈ Finset.range (f.natDegree + 1),
      ((∏ s ∈ Finset.range (f.natDegree + 1), ds s : ℕ) : ℚ) *
        ((r %ₘ f).coeff s • h ^ s) i j ∈ (Int.castRingHom ℚ).range := by
    intro s hs
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem ds hs
    obtain ⟨z, hz⟩ := p341_den_mul ((h ^ s) i j) (ds s) (hds s i j)
    refine ⟨(r %ₘ f).coeff s * c * z, ?_⟩
    rw [Matrix.smul_apply, hc, zsmul_eq_mul, eq_intCast]
    push_cast
    rw [← hz]
    ring
  obtain ⟨z, hz⟩ := Subring.sum_mem _ hmem
  exact ⟨z, hz.symm⟩

theorem p341_K_nat {m : ℕ} (p : ℕ) (hp : p.Prime) (c h : Matrix (Fin m) (Fin m) ℚ)
    (hc : h ^ (p ^ m).factorial = c) (f : Polynomial ℤ)
    (hfmap : f.map (Int.castRingHom ℚ) = h.charpoly) (u : ℤ) (hu : f.coeff 0 = u)
    (huu : u * u = 1) :
    ∃ E : ℕ, ∀ n : ℕ, ∀ i j, (c ^ (p ^ E * n)) i j ∈ p341_R p hp := by
  have hf : f.Monic := Polynomial.monic_of_injective Int.cast_injective
    (by rw [hfmap]; exact Matrix.charpoly_monic h)
  have hdeg : f.natDegree = m := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f,
      hfmap, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfh : Polynomial.aeval h f = 0 := by
    have h0 : f.map (algebraMap ℤ ℚ) = h.charpoly := hfmap
    rw [← Polynomial.aeval_map_algebraMap ℚ h f, h0]
    exact Matrix.aeval_self_charpoly h
  obtain ⟨d, hd0, hd⟩ := p341_K5 h f hf hfh
  obtain ⟨E, d', hd', hdE⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0.ne' p hp.ne_one
  refine ⟨E, fun n i j => ?_⟩
  obtain ⟨r, hr⟩ := p341_K34 f hf u hu huu p hp E n
  rw [hdeg] at hr
  obtain ⟨q, hq⟩ := hr
  have h1 := congrArg (Polynomial.aeval h) hq
  rw [map_mul, hfh, zero_mul, map_sub, map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1
  have h2 : c ^ (p ^ E * n) = 1 + ((p : ℤ) ^ (E + 1)) • Polynomial.aeval h r := by
    rw [← hc, ← pow_mul, ← mul_assoc]
    exact eq_add_of_sub_eq' (sub_eq_zero.mp h1)
  rw [h2, Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul]
  refine (p341_R p hp).add_mem ?_ ?_
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · obtain ⟨z, hz⟩ := hd r i j
    have hd0' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hd'0 : (d' : ℚ) ≠ 0 := by
      intro h0
      apply hd0'
      rw [hdE]
      push_cast
      rw [h0, mul_zero]
    have e : (((p : ℤ) ^ (E + 1) : ℤ) : ℚ) * (Polynomial.aeval h r) i j =
        (((p : ℤ) * z : ℤ) : ℚ) / ((d' : ℤ) : ℚ) := by
      have h3 : (Polynomial.aeval h r) i j = (z : ℚ) / (d : ℚ) := by
        rw [← hz]
        field_simp
      rw [h3, hdE]
      push_cast
      field_simp
      ring
    rw [e]
    exact p341_R_div p hp _ _ (by exact_mod_cast hd')

theorem p341_roots {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (g : Matrix.GeneralLinearGroup (Fin m) ℚ) (hg : g ∈ G)
    (N : ℕ) (hN : N ≠ 0) : ∃ h ∈ G, h ^ N = g := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have key : (φ.symm (Multiplicative.ofAdd (Multiplicative.toAdd (φ ⟨g, hg⟩) / N))) ^ N =
      ⟨g, hg⟩ := by
    apply φ.injective
    rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul, nsmul_eq_mul]
    have e : (N : ℚ) * (Multiplicative.toAdd (φ ⟨g, hg⟩) / N) = Multiplicative.toAdd (φ ⟨g, hg⟩) := by
      field_simp
    rw [e]
    rfl
  refine ⟨_, Subtype.coe_prop
    (φ.symm (Multiplicative.ofAdd (Multiplicative.toAdd (φ ⟨g, hg⟩) / N))), ?_⟩
  have h2 := congrArg Subtype.val key
  rw [Subgroup.coe_pow] at h2
  exact h2

theorem p341_cyc {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (g₁ g₂ : Matrix.GeneralLinearGroup (Fin m) ℚ)
    (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) :
    ∃ c ∈ G, ∃ a₁ a₂ : ℤ, g₁ = c ^ a₁ ∧ g₂ = c ^ a₂ := by
  have hx : ∀ x : ℚ, (x.num : ℚ) = x * x.den := fun x => (Rat.mul_den_eq_num x).symm
  have hd : ∀ x : ℚ, (x.den : ℚ) ≠ 0 := fun x => Nat.cast_ne_zero.mpr x.den_nz
  have key : ∀ (g : Matrix.GeneralLinearGroup (Fin m) ℚ) (hg : g ∈ G) (a : ℤ) (D : ℚ),
      (a : ℚ) * (1 / D) = Multiplicative.toAdd (φ ⟨g, hg⟩) →
      g = ((φ.symm (Multiplicative.ofAdd (1 / D)) : G) :
        Matrix.GeneralLinearGroup (Fin m) ℚ) ^ a := by
    intro g hg a D hD
    have h3 : (φ.symm (Multiplicative.ofAdd (1 / D))) ^ a = ⟨g, hg⟩ := by
      apply φ.injective
      rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, zsmul_eq_mul, hD]
      rfl
    have h4 := congrArg Subtype.val h3
    rw [Subgroup.coe_zpow] at h4
    exact h4.symm
  refine ⟨_, Subtype.coe_prop (φ.symm (Multiplicative.ofAdd
      (1 / (((Multiplicative.toAdd (φ ⟨g₁, h₁⟩)).den : ℚ) *
        ((Multiplicative.toAdd (φ ⟨g₂, h₂⟩)).den : ℚ))))),
    (Multiplicative.toAdd (φ ⟨g₁, h₁⟩)).num * (Multiplicative.toAdd (φ ⟨g₂, h₂⟩)).den,
    (Multiplicative.toAdd (φ ⟨g₂, h₂⟩)).num * (Multiplicative.toAdd (φ ⟨g₁, h₁⟩)).den, ?_, ?_⟩
  · apply key g₁ h₁
    have := hd (Multiplicative.toAdd (φ ⟨g₁, h₁⟩))
    have := hd (Multiplicative.toAdd (φ ⟨g₂, h₂⟩))
    push_cast
    rw [hx]
    field_simp
  · apply key g₂ h₂
    have := hd (Multiplicative.toAdd (φ ⟨g₁, h₁⟩))
    have := hd (Multiplicative.toAdd (φ ⟨g₂, h₂⟩))
    push_cast
    rw [hx]
    field_simp

theorem p341_pow_mem {m : ℕ} (R : Subring ℚ) (c : Matrix.GeneralLinearGroup (Fin m) ℚ)
    (h1 : ∀ i j, c.val i j ∈ R) : ∀ (k : ℕ) (i j : Fin m), (c ^ k).val i j ∈ R := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ k ih =>
    rw [pow_succ, Units.val_mul]
    exact p341_mul_mem R _ _ ih h1

theorem p341_zpow_mem {m : ℕ} (R : Subring ℚ) (c : Matrix.GeneralLinearGroup (Fin m) ℚ)
    (h1 : ∀ i j, c.val i j ∈ R) (h2 : ∀ i j, (c⁻¹).val i j ∈ R) :
    ∀ (k : ℤ) (i j : Fin m), (c ^ k).val i j ∈ R := by
  intro k
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    exact p341_pow_mem R c h1 n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact p341_pow_mem R c⁻¹ h2 n

theorem p341_intchar {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (g : Matrix.GeneralLinearGroup (Fin m) ℚ) (hg : g ∈ G) :
    ∃ F : Polynomial ℤ, F.map (Int.castRingHom ℚ) = g.val.charpoly := by
  apply p341_K1
  intro j
  obtain ⟨h, _, e⟩ := p341_roots G φ g hg (2 ^ j) (pow_ne_zero _ (by norm_num))
  exact ⟨h.val, by rw [← Units.val_pow_eq_pow_val, e]⟩

theorem p341_unitconst {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (h : Matrix.GeneralLinearGroup (Fin m) ℚ) (hh : h ∈ G)
    (F : Polynomial ℤ) (hF : F.map (Int.castRingHom ℚ) = h.val.charpoly) :
    F.coeff 0 * F.coeff 0 = 1 := by
  obtain ⟨F', hF'⟩ := p341_intchar G φ h⁻¹ (G.inv_mem hh)
  have d1 : h.val.det = (-1) ^ m * (F.coeff 0 : ℚ) := by
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hF, Polynomial.coeff_map, eq_intCast,
      Fintype.card_fin]
  have d2 : (h⁻¹).val.det = (-1) ^ m * (F'.coeff 0 : ℚ) := by
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hF', Polynomial.coeff_map, eq_intCast,
      Fintype.card_fin]
  have d3 : h.val.det * (h⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [d1, d2] at d3
  have hsq : ((-1 : ℚ) ^ m) * ((-1) ^ m) = 1 := by
    rw [← mul_pow]
    norm_num
  have d4 : (F.coeff 0 : ℚ) * (F'.coeff 0 : ℚ) = 1 := by
    calc (F.coeff 0 : ℚ) * (F'.coeff 0 : ℚ)
        = (((-1 : ℚ) ^ m) * ((-1) ^ m)) * ((F.coeff 0 : ℚ) * (F'.coeff 0 : ℚ)) := by
          rw [hsq, one_mul]
      _ = (-1) ^ m * (F.coeff 0 : ℚ) * ((-1) ^ m * (F'.coeff 0 : ℚ)) := by ring
      _ = 1 := d3
  have d5 : F.coeff 0 * F'.coeff 0 = 1 := by exact_mod_cast d4
  rcases Int.eq_one_or_neg_one_of_mul_eq_one d5 with h1 | h1
  · rw [h1]
    norm_num
  · rw [h1]
    norm_num

theorem p341_K_natG {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (c : Matrix.GeneralLinearGroup (Fin m) ℚ) (hc : c ∈ G)
    (p : ℕ) (hp : p.Prime) :
    ∃ E : ℕ, ∀ n : ℕ, ∀ i j, (c ^ (p ^ E * n)).val i j ∈ p341_R p hp := by
  obtain ⟨h, hh, e⟩ := p341_roots G φ c hc (p ^ m).factorial (Nat.factorial_ne_zero _)
  obtain ⟨F, hF⟩ := p341_intchar G φ h hh
  obtain ⟨E, hE⟩ := p341_K_nat p hp c.val h.val (by rw [← Units.val_pow_eq_pow_val, e]) F hF
    (F.coeff 0) rfl (p341_unitconst G φ h hh F hF)
  refine ⟨E, fun n i j => ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact hE n i j

theorem p341_K {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (c : Matrix.GeneralLinearGroup (Fin m) ℚ) (hc : c ∈ G)
    (p : ℕ) (hp : p.Prime) :
    ∃ E : ℕ, ∀ k : ℤ, (p : ℤ) ^ E ∣ k → ∀ i j, (c ^ k).val i j ∈ p341_R p hp := by
  obtain ⟨E₁, hE₁⟩ := p341_K_natG G φ c hc p hp
  obtain ⟨E₂, hE₂⟩ := p341_K_natG G φ c⁻¹ (G.inv_mem hc) p hp
  refine ⟨E₁ + E₂, ?_⟩
  rintro k ⟨q, rfl⟩ i j
  obtain ⟨qn, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have e : (p : ℤ) ^ (E₁ + E₂) * (qn : ℤ) = ((p ^ E₁ * (p ^ E₂ * qn) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, zpow_natCast]
    exact hE₁ _ i j
  · have e : (p : ℤ) ^ (E₁ + E₂) * (-(qn : ℤ)) = -((p ^ E₂ * (p ^ E₁ * qn) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, zpow_neg, zpow_natCast, ← inv_pow]
    exact hE₂ _ i j

theorem p341_approx {m : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℚ))
    (φ : G ≃* Multiplicative ℚ) (g₁ g₂ : Matrix.GeneralLinearGroup (Fin m) ℚ)
    (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) (J : ℕ → Prop) :
    ∃ y ∈ G, ∀ (p : ℕ) (hp : p.Prime),
      (J p → (∀ i j, (g₁⁻¹ * y).val i j ∈ p341_R p hp) ∧
        (∀ i j, (y⁻¹ * g₁).val i j ∈ p341_R p hp)) ∧
      (¬ J p → (∀ i j, (g₂⁻¹ * y).val i j ∈ p341_R p hp) ∧
        (∀ i j, (y⁻¹ * g₂).val i j ∈ p341_R p hp)) := by
  classical
  obtain ⟨c, hc, a₁, a₂, rfl, rfl⟩ := p341_cyc G φ g₁ g₂ h₁ h₂
  obtain ⟨d1, hd1, hdd1⟩ := p341_exists_den c.val
  obtain ⟨d2, hd2, hdd2⟩ := p341_exists_den (c⁻¹).val
  have hK : ∀ p : ℕ, ∃ E : ℕ, ∀ hp : p.Prime, ∀ k : ℤ, (p : ℤ) ^ E ∣ k →
      ∀ i j, (c ^ k).val i j ∈ p341_R p hp := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨E, hE⟩ := p341_K G φ c hc p hp
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose E hE using hK
  have hcop : Nat.Coprime (∏ p ∈ (d1 * d2).primeFactors.filter J, p ^ E p)
      (∏ p ∈ (d1 * d2).primeFactors.filter (fun p => ¬ J p), p ^ E p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Finset.mem_filter] at hp hq
    apply Nat.Coprime.pow
    rw [Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp.1)
      (Nat.prime_of_mem_primeFactors hq.1)]
    rintro rfl
    exact hq.2 hp.2
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hint : ∀ (p : ℕ) (hp : p.Prime) (k : ℤ), (¬ p ∣ d1 * d2 ∨ (p : ℤ) ^ E p ∣ k) →
      ∀ i j, (c ^ k).val i j ∈ p341_R p hp := by
    intro p hp k hk
    rcases hk with hk | hk
    · apply p341_zpow_mem
      · intro i j
        rw [p341_R_mem]
        intro hdv
        exact hk ((hdv.trans (hdd1 i j)).trans (dvd_mul_right _ _))
      · intro i j
        rw [p341_R_mem]
        intro hdv
        exact hk ((hdv.trans (hdd2 i j)).trans (dvd_mul_left _ _))
    · exact hE p hp k hk
  have key : ∀ (a z : ℤ) (T : Finset ℕ), ((∏ p ∈ T, p ^ E p : ℕ) : ℤ) ∣ z - a →
      ∀ (p : ℕ) (hp : p.Prime), (p ∣ d1 * d2 → p ∈ T) →
      (∀ i j, ((c ^ a)⁻¹ * c ^ z).val i j ∈ p341_R p hp) ∧
        (∀ i j, ((c ^ z)⁻¹ * c ^ a).val i j ∈ p341_R p hp) := by
    intro a z T hdvd p hp hT
    have e1 : (c ^ a)⁻¹ * c ^ z = c ^ (z - a) := by
      rw [← zpow_neg, ← zpow_add]
      congr 1
      ring
    have e2 : (c ^ z)⁻¹ * c ^ a = c ^ (-(z - a)) := by
      rw [← zpow_neg, ← zpow_add]
      congr 1
      ring
    have hcond : ¬ p ∣ d1 * d2 ∨ (p : ℤ) ^ E p ∣ z - a := by
      by_cases hpd : p ∣ d1 * d2
      · right
        have h3 : p ^ E p ∣ ∏ p ∈ T, p ^ E p :=
          Finset.dvd_prod_of_mem (fun p => p ^ E p) (hT hpd)
        have h4 : ((p ^ E p : ℕ) : ℤ) ∣ ((∏ p ∈ T, p ^ E p : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr h3
        rw [Nat.cast_pow] at h4
        exact h4.trans hdvd
      · left
        exact hpd
    have hcond' : ¬ p ∣ d1 * d2 ∨ (p : ℤ) ^ E p ∣ -(z - a) := by
      rcases hcond with h | h
      · exact Or.inl h
      · exact Or.inr ((dvd_neg).mpr h)
    rw [e1, e2]
    exact ⟨hint p hp _ hcond, hint p hp _ hcond'⟩
  have hd12 : d1 * d2 ≠ 0 := (Nat.mul_pos hd1 hd2).ne'
  refine ⟨c ^ (a₁ * β * (∏ p ∈ (d1 * d2).primeFactors.filter (fun p => ¬ J p), p ^ E p : ℕ) +
    a₂ * α * (∏ p ∈ (d1 * d2).primeFactors.filter J, p ^ E p : ℕ)), G.zpow_mem hc _, ?_⟩
  intro p hp
  constructor
  · intro hJ
    refine key a₁ _ ((d1 * d2).primeFactors.filter J) ?_ p hp ?_
    · exact ⟨α * (a₂ - a₁), by linear_combination a₁ * hαβ⟩
    · intro hpd
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hpd, hd12⟩, hJ⟩
  · intro hJ
    refine key a₂ _ ((d1 * d2).primeFactors.filter (fun p => ¬ J p)) ?_ p hp ?_
    · exact ⟨β * (a₁ - a₂), by linear_combination a₂ * hαβ⟩
    · intro hpd
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hpd, hd12⟩, hJ⟩

end Mo383352Corrected

open OMA.S_mo_383352 Mo383352Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_383352.main := by
  intro n A G _ hA _ _ hfix hiso
  obtain ⟨φ⟩ := hiso
  have hM : ∀ g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℚ, (g⁻¹).val * A * g.val ≠ 0 := by
    intro g h0
    apply hA
    have e : g.val * ((g⁻¹).val * A * g.val) * (g⁻¹).val =
        (g.val * (g⁻¹).val) * A * (g.val * (g⁻¹).val) := by
      simp only [Matrix.mul_assoc]
    rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one] at e
    rw [← e, h0, Matrix.mul_zero, Matrix.zero_mul]
  simp only [OMA.S_mo_383352.IsAddSubgroupSet, OMA.S_mo_383352.TargetSet, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := p341_exists_minscale _ (hM 1)
    refine ⟨1, G.one_mem, t, ht, fun _ => 0, ?_⟩
    simp only [Int.cast_zero, Pi.single_zero]
    exact Matrix.mulVec_zero _
  · rintro a ⟨g₁, hg₁, t₁, ht₁, v₁, hv₁⟩ b ⟨g₂, hg₂, t₂, ht₂, v₂, hv₂⟩
    obtain ⟨y, hy, hyp⟩ := p341_approx G φ g₁ g₂ hg₁ hg₂
      (fun p => ∃ hp : p.Prime, ∃ ρ ∈ p341_R p hp, (b : ℚ) = ρ * a)
    obtain ⟨ty, hty⟩ := p341_exists_minscale _ (hM y)
    refine ⟨y, hy, ty, hty, ?_⟩
    apply p341_local_global
    intro p hp
    have hconj : ∀ g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℚ,
        (y⁻¹).val * A * y.val =
          (y⁻¹ * g).val * ((g⁻¹).val * A * g.val) * (g⁻¹ * y).val := by
      intro g
      have e : (y⁻¹ * g).val * ((g⁻¹).val * A * g.val) * (g⁻¹ * y).val =
          (y⁻¹).val * (g.val * (g⁻¹).val) * A * (g.val * (g⁻¹).val) * y.val := by
        rw [Units.val_mul, Units.val_mul]
        simp only [Matrix.mul_assoc]
      rw [e, Units.mul_inv, Matrix.mul_one, Matrix.mul_one]
    have hWW : ∀ g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℚ,
        (g⁻¹ * y).val * (y⁻¹ * g).val = 1 := by
      intro g
      rw [← Units.val_mul]
      have e : g⁻¹ * y * (y⁻¹ * g) = 1 := by group
      rw [e, Units.val_one]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    by_cases hJ : ∃ hp : p.Prime, ∃ ρ ∈ p341_R p hp, (b : ℚ) = ρ * a
    · obtain ⟨_, ρ, hρ, hbρ⟩ := hJ
      obtain ⟨hw, hw'⟩ := (hyp p hp).1 ⟨hp, ρ, hρ, hbρ⟩
      have hv : (t₁ • ((g₁⁻¹).val * A * g₁.val)).mulVec ((1 + ρ) • fun i => (v₁ i : ℚ)) =
          Pi.single 0 (((a + b : ℤ)) : ℚ) := by
        rw [Matrix.mulVec_smul, hv₁, ← Pi.single_smul, smul_eq_mul]
        congr 1
        push_cast
        rw [hbρ]
        ring
      exact p341_transfer p hp _ _ _ _ (hWW g₁) (hconj g₁)
        (hfix _ (G.mul_mem (G.inv_mem hy) hg₁)) hw hw' t₁ ty ht₁ hty _ _
        (fun i => mul_mem (add_mem (one_mem _) hρ) (intCast_mem _ _)) hv
    · have hρ' : ∃ ρ ∈ p341_R p hp, (a : ℚ) = ρ * b := by
        by_cases ha : (a : ℚ) = 0
        · exact ⟨0, zero_mem _, by rw [ha, zero_mul]⟩
        · have hr : (b : ℚ) / a ∉ p341_R p hp := fun h => hJ ⟨hp, _, h, by field_simp⟩
          have h1 := p341_R_inv p hp _ hr
          have hb : (b : ℚ) ≠ 0 := by
            intro hb
            apply hr
            rw [hb, zero_div]
            exact zero_mem _
          refine ⟨p * (((b : ℚ) / a)⁻¹ / p), mul_mem (natCast_mem _ p) h1, ?_⟩
          field_simp
      obtain ⟨ρ, hρ, haρ⟩ := hρ'
      obtain ⟨hw, hw'⟩ := (hyp p hp).2 hJ
      have hv : (t₂ • ((g₂⁻¹).val * A * g₂.val)).mulVec ((1 + ρ) • fun i => (v₂ i : ℚ)) =
          Pi.single 0 (((a + b : ℤ)) : ℚ) := by
        rw [Matrix.mulVec_smul, hv₂, ← Pi.single_smul, smul_eq_mul]
        congr 1
        push_cast
        rw [haρ]
        ring
      exact p341_transfer p hp _ _ _ _ (hWW g₂) (hconj g₂)
        (hfix _ (G.mul_mem (G.inv_mem hy) hg₂)) hw hw' t₂ ty ht₂ hty _ _
        (fun i => mul_mem (add_mem (one_mem _) hρ) (intCast_mem _ _)) hv
  · rintro a ⟨g, hg, t, ht, v, hv⟩
    refine ⟨g, hg, t, ht, fun i => -v i, ?_⟩
    have e : (fun i => ((-v i : ℤ) : ℚ)) = -(fun i => (v i : ℚ)) := by
      funext i
      rw [Pi.neg_apply, Int.cast_neg]
    rw [e, Matrix.mulVec_neg, hv]
    push_cast
    rw [Pi.single_neg]
