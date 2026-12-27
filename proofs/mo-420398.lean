import OMAStatements.S_mo_420398

import Mathlib

/-!
# The element-wise fusion condition does not imply the centralizer condition

G = the symmetric group on 6 points, H = the alternating group, p = 3, P a Sylow 3-subgroup containing
a = (0 1 2) and b = (3 4 5) (the centralizer of {a, b} has exponent 3, so it lies in a Sylow 3-subgroup).
P ≤ H because elements of 3-power order are even. Every x with x⁹ = 1 commutes with some odd permutation c, so
for odd g the even element g * c conjugates x as g does: the element-wise condition holds. The centralizer of P
lies in the centralizer of {a, b}, which lies in P ≤ H; so for K = P and an odd g no h in H has h⁻¹ * g in the
centralizer of P, although g * x * g⁻¹ is in H for all x in P.
-/

namespace Mo420398Corrected
open OMA.S_mo_420398

/-- Six points, in an arbitrary universe. -/
abbrev p418_X.{u} : Type u := ULift.{u} (Fin 6)

/-- The 3-cycle on the first three points. -/
def p418_a.{u} : Equiv.Perm p418_X.{u} :=
  Equiv.swap (ULift.up 0) (ULift.up 1) * Equiv.swap (ULift.up 1) (ULift.up 2)

/-- The 3-cycle on the last three points. -/
def p418_b.{u} : Equiv.Perm p418_X.{u} :=
  Equiv.swap (ULift.up 3) (ULift.up 4) * Equiv.swap (ULift.up 4) (ULift.up 5)

/-- A product of three transpositions built from `x` and two points. -/
def p418_c.{u} (x : Equiv.Perm p418_X.{u}) (i j : p418_X.{u}) : Equiv.Perm p418_X.{u} :=
  Equiv.swap i j * Equiv.swap (x i) (x j) * Equiv.swap (x (x i)) (x (x j))

theorem p418_d0.{u} : p418_b.{u} * p418_a.{u} = p418_a.{u} * p418_b.{u} := by
  decide +kernel

/-- Everything commuting with both 3-cycles has order dividing 3. -/
theorem p418_d1.{u} : ∀ c : Equiv.Perm p418_X.{u},
    c * p418_a = p418_a * c → c * p418_b = p418_b * c → c ^ 3 = 1 := by
  decide +kernel

/-- Every element of 3-power order commutes with one of the products `p418_c`. -/
theorem p418_d2.{u} : ∀ x : Equiv.Perm p418_X.{u}, x ^ 9 = 1 →
    ∃ i j : p418_X.{u}, i ≠ j ∧ p418_c x i j * x = x * p418_c x i j := by
  decide +kernel

theorem p418_sign_c.{u} (x : Equiv.Perm p418_X.{u}) (i j : p418_X.{u}) (hij : i ≠ j) :
    Equiv.Perm.sign (p418_c x i j) = -1 := by
  unfold p418_c
  rw [map_mul, map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap (x.injective.ne hij),
    Equiv.Perm.sign_swap (x.injective.ne (x.injective.ne hij))]
  decide

theorem p418_card.{u} : Fintype.card (Equiv.Perm p418_X.{u}) = 720 := by
  rw [Fintype.card_perm, Fintype.card_ulift, Fintype.card_fin]
  rfl

/-- An element of 3-power order in the symmetric group on six points has order dividing 9. -/
theorem p418_pow9.{u} (x : Equiv.Perm p418_X.{u}) (k : ℕ) (hk : x ^ 3 ^ k = 1) : x ^ 9 = 1 := by
  have h1 : orderOf x ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x ∣ 720 := by
    have h := orderOf_dvd_card (x := x)
    rw [p418_card] at h
    exact h
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h1
  have hj2 : j ≤ 2 := by
    by_contra hcon
    have h3 : 3 ≤ j := by omega
    have h27 : 3 ^ 3 ∣ 720 := by
      rw [hj] at h2
      exact Dvd.dvd.trans (pow_dvd_pow 3 h3) h2
    exact absurd h27 (by decide)
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hj]
  exact pow_dvd_pow 3 hj2

/-- The abstract mechanism: a subgroup of index two given by a character, a Sylow subgroup inside it
whose elements each commute with something outside, and whose centralizer lies inside. -/
theorem p418_abs {G : Type*} [Group G] (p : ℕ) (χ : G →* ℤˣ) (P : Sylow p G)
    (hPH : P.toSubgroup ≤ χ.ker)
    (hE : ∀ x ∈ P.toSubgroup, ∃ c, χ c = -1 ∧ c * x = x * c)
    (hC : ∀ c ∈ Subgroup.centralizer (P.toSubgroup : Set G), χ c = 1)
    (g0 : G) (hg0 : χ g0 = -1) :
    ¬ ((∀ (K : Subgroup G), IsPGroup p K → K ≤ χ.ker → ∀ g : G,
        (∀ x ∈ K, g*x*g⁻¹ ∈ χ.ker) → ∃ h ∈ χ.ker, h⁻¹*g ∈ Subgroup.centralizer (K : Set G)) ↔
      (∀ x ∈ P.toSubgroup, ∀ g : G, g*x*g⁻¹ ∈ P.toSubgroup → ∃ h ∈ χ.ker, g*x*g⁻¹ = h*x*h⁻¹)) := by
  intro hiff
  have hR : ∀ x ∈ P.toSubgroup, ∀ g : G, g*x*g⁻¹ ∈ P.toSubgroup →
      ∃ h ∈ χ.ker, g*x*g⁻¹ = h*x*h⁻¹ := by
    intro x hx g _
    rcases Int.units_eq_one_or (χ g) with h1 | h1
    · exact ⟨g, MonoidHom.mem_ker.mpr h1, rfl⟩
    · obtain ⟨c, hc, hcx⟩ := hE x hx
      refine ⟨g * c, MonoidHom.mem_ker.mpr ?_, ?_⟩
      · rw [map_mul, h1, hc, neg_mul_neg, one_mul]
      · rw [mul_inv_rev, mul_assoc g c x, hcx]
        group
  obtain ⟨h, hh, hcen⟩ := hiff.mpr hR P.toSubgroup P.isPGroup' hPH g0 (fun x hx => by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_mul, map_inv, mul_comm (χ g0) (χ x), mul_inv_cancel_right]
    exact MonoidHom.mem_ker.mp (hPH hx))
  have h2 := hC _ hcen
  rw [map_mul, map_inv, MonoidHom.mem_ker.mp hh, hg0, inv_one, one_mul] at h2
  exact absurd h2 (by decide)

/-- A Sylow 3-subgroup of the symmetric group on six points with the three properties. -/
theorem p418_concrete.{u} : ∃ P : Sylow 3 (Equiv.Perm p418_X.{u}),
    P.toSubgroup ≤ (Equiv.Perm.sign (α := p418_X.{u})).ker ∧
    (∀ x ∈ P.toSubgroup, ∃ c, Equiv.Perm.sign c = -1 ∧ c * x = x * c) ∧
    (∀ c ∈ Subgroup.centralizer (P.toSubgroup : Set (Equiv.Perm p418_X.{u})),
      Equiv.Perm.sign c = 1) := by
  have hQ : IsPGroup 3 (Subgroup.centralizer
      ({p418_a.{u}, p418_b.{u}} : Set (Equiv.Perm p418_X.{u}))) := by
    rintro ⟨c, hc⟩
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one]
    exact p418_d1 c (hc p418_a (Set.mem_insert _ _)).symm
      (hc p418_b (Set.mem_insert_of_mem _ rfl)).symm
  obtain ⟨P, hQP⟩ := hQ.exists_le_sylow
  have haP : p418_a.{u} ∈ P.toSubgroup := by
    apply hQP
    rintro h (rfl | rfl)
    · rfl
    · exact p418_d0
  have hbP : p418_b.{u} ∈ P.toSubgroup := by
    apply hQP
    rintro h (rfl | rfl)
    · exact p418_d0.symm
    · rfl
  have hpow : ∀ x ∈ P.toSubgroup, ∃ k : ℕ, x ^ 3 ^ k = 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hsign : ∀ x ∈ P.toSubgroup, Equiv.Perm.sign x = 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := hpow x hx
    have h1 : Equiv.Perm.sign x ^ 3 ^ k = 1 := by rw [← map_pow, hk, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign x) with h | h
    · exact h
    · rw [h, Odd.neg_one_pow (Odd.pow (by decide : Odd 3))] at h1
      exact absurd h1 (by decide)
  refine ⟨P, fun x hx => MonoidHom.mem_ker.mpr (hsign x hx), ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := hpow x hx
    obtain ⟨i, j, hij, hcomm⟩ := p418_d2 x (p418_pow9 x k hk)
    exact ⟨p418_c x i j, p418_sign_c x i j hij, hcomm⟩
  · intro c hc
    apply hsign
    apply hQP
    rintro h (rfl | rfl)
    · exact hc _ haP
    · exact hc _ hbP

end Mo420398Corrected

open OMA.S_mo_420398 Mo420398Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420398.main) := by
  intro hmain
  obtain ⟨P, hPH, hE, hC⟩ := p418_concrete
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact p418_abs 3 Equiv.Perm.sign P hPH hE hC
    (Equiv.swap (ULift.up 0) (ULift.up 1)) (Equiv.Perm.sign_swap (by decide))
    (hmain 3 (Equiv.Perm.sign (α := p418_X)).ker P hPH)
