import OMAStatements.S_mo_292341

import Mathlib

/-!
# MO 292341: abelian groups with trivial Tate module

Q = ℚ_p/ℤ_p is divisible and p-power torsion; c = class of 1/p has order p.
Remark: finite A - Lagrange and divisibility of Q; infinite witness ℤ (Q is torsion).
Characterization. If no p-divisible subgroup has an element of order p: the image of a hom is p-divisible, so
multiplication by p is injective on it, and every value is killed by a power of p. Conversely, if a
p-divisible H contains x ≠ 0 with p x = 0, the p-power torsion T of H is divisible, hence injective (Baer), and
the map ℤ/p → T, 1 ↦ x extends along ℤ/p → Q, 1 ↦ c to a nonzero hom.
Literal reading fails: W = {(t, v) ∈ Q × ⨁_n Q : p^n v_n = 0, p t = Σ v_n}. A hom Q → W has zero second
component (q = p^n q') and then a p-torsion divisible image, so it is zero; x = (c, 0) has order p and
x = p^n (t, δ_n(p t)) with p^n t = c.
-/

namespace Mo292341Corrected
open OMA.S_mo_292341

theorem p487_div (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0)
    (q : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) : ∃ q' : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup, n • q' = q := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨QuotientAddGroup.mk (y / (n : ℚ_[p])), ?_⟩
  have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ y hn']

theorem p487_mk_zero (p : ℕ) [Fact p.Prime] (y : ℚ_[p]) (hy : ‖y‖ ≤ 1) :
    (QuotientAddGroup.mk y : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0 :=
  (QuotientAddGroup.eq_zero_iff y).mpr hy

theorem p487_mk_zero_iff (p : ℕ) [Fact p.Prime] (y : ℚ_[p]) :
    (QuotientAddGroup.mk y : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0 ↔ ‖y‖ ≤ 1 :=
  QuotientAddGroup.eq_zero_iff y

theorem p487_tors (p : ℕ) [Fact p.Prime]
    (q : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) : ∃ n : ℕ, p ^ n • q = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖y‖ hp1
  refine ⟨n, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  apply p487_mk_zero
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hn.le

theorem p487_c_smul (p : ℕ) [Fact p.Prime] :
    p • (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹) : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← QuotientAddGroup.mk_nsmul]
  apply p487_mk_zero
  rw [nsmul_eq_mul, mul_inv_cancel₀ hp0, norm_one]

theorem p487_c_zsmul (p : ℕ) [Fact p.Prime] (m : ℤ)
    (h : m • (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹) : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0) :
    (p : ℤ) ∣ m := by
  rw [← QuotientAddGroup.mk_zsmul, p487_mk_zero_iff, zsmul_eq_mul, norm_mul, norm_inv, Padic.norm_p, inv_inv] at h
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : ‖(m : ℚ_[p])‖ < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ≤ ‖(m : ℚ_[p])‖ := not_lt.mp hge
    nlinarith
  exact Padic.norm_intCast_lt_one_iff.mp hlt

theorem p487_c_ne (p : ℕ) [Fact p.Prime] :
    (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹) : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) • (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹) : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0 := by
    rw [one_zsmul]; exact h
  have h2 := p487_c_zsmul p 1 h1
  have h3 : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h2
  have h4 := (Fact.out : p.Prime).one_lt
  omega

theorem p487_core (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T]
    (hT : ∀ n : ℕ, n ≠ 0 → ∀ t : T, ∃ t' : T, n • t' = t) (x : T) (hx : p • x = 0) (hx0 : x ≠ 0) :
    ∃ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ T, f ≠ 0 := by
  have hsurj : ∀ {n : ℤ}, n ≠ 0 → Function.Surjective (fun a => n • a : T → T) := by
    intro n hn t
    have hn' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    obtain ⟨t', ht'⟩ := hT n.natAbs hn' t
    rcases Int.natAbs_eq n with h | h
    · refine ⟨t', ?_⟩
      show n • t' = t
      rw [h, natCast_zsmul]; exact ht'
    · refine ⟨-t', ?_⟩
      show n • (-t') = t
      rw [h, neg_zsmul, natCast_zsmul, smul_neg, neg_neg]; exact ht'
  have : DivisibleBy T ℤ := divisibleByOfSMulRightSurj T ℤ hsurj
  have hB : Module.Baer ℤ T := Module.Baer.of_divisible T
  have hx' : (zmultiplesHom T x) (p : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact hx
  have hc' : (zmultiplesHom (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)
      (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹))) (p : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact p487_c_smul p
  have hinj : Function.Injective (ZMod.lift p ⟨zmultiplesHom (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)
      (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹)), hc'⟩) := by
    rw [ZMod.lift_injective]
    intro m hm
    rw [zmultiplesHom_apply] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr (p487_c_zsmul p m hm)
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom hB _ hinj (ZMod.lift p ⟨zmultiplesHom T x, hx'⟩)
  refine ⟨h, fun h0 => hx0 ?_⟩
  have h1 := congrArg (fun g : ZMod p →+ T => g ((1 : ℤ) : ZMod p)) hh
  simp only [AddMonoidHom.comp_apply, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul] at h1
  rw [← h1, h0, AddMonoidHom.zero_apply]

theorem p487_first (p : ℕ) [Fact p.Prime] :
    (∀ (A : Type) [AddCommGroup A] [Finite A],
        ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ∧
      ∃ (A : Type) (_ : AddCommGroup A), Infinite A ∧
        ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0 := by
  refine ⟨?_, ℤ, Int.instAddCommGroup, Int.infinite, ?_⟩
  · intro A _ _ f
    refine AddMonoidHom.ext (fun q => ?_)
    have hn : Nat.card A ≠ 0 := Nat.card_pos.ne'
    obtain ⟨q', rfl⟩ := p487_div p (Nat.card A) hn q
    rw [map_nsmul, AddMonoidHom.zero_apply]
    exact card_nsmul_eq_zero'
  · intro f
    refine AddMonoidHom.ext (fun q => ?_)
    obtain ⟨n, hn⟩ := p487_tors p q
    have h1 : p ^ n • f q = 0 := by rw [← map_nsmul, hn, map_zero]
    have hp : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
    rw [AddMonoidHom.zero_apply]
    exact (smul_eq_zero.mp h1).resolve_left hp

theorem p487_a_mpr (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A]
    (hA : ∀ H : AddSubgroup A, (∀ h ∈ H, ∃ h' ∈ H, p • h' = h) → ∀ x ∈ H, p • x = 0 → x = 0) :
    ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0 := by
  intro f
  have hdiv : ∀ h ∈ f.range, ∃ h' ∈ f.range, p • h' = h := by
    rintro h ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := p487_div p p (Fact.out : p.Prime).ne_zero q
    exact ⟨f q', ⟨q', rfl⟩, (map_nsmul f p q').symm⟩
  have h1 := hA f.range hdiv
  have h2 : ∀ n : ℕ, ∀ z ∈ f.range, p ^ n • z = 0 → z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z _ hz
      rw [pow_zero, one_nsmul] at hz
      exact hz
    | succ n ih =>
      intro z hz hpz
      rw [pow_succ, mul_nsmul] at hpz
      exact ih z hz (h1 (p ^ n • z) (AddSubgroup.nsmul_mem f.range hz (p ^ n)) hpz)
  refine AddMonoidHom.ext (fun q => ?_)
  obtain ⟨n, hn⟩ := p487_tors p q
  rw [AddMonoidHom.zero_apply]
  refine h2 n (f q) ⟨q, rfl⟩ ?_
  rw [← map_nsmul, hn, map_zero]

theorem p487_divT (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] (H : AddSubgroup A)
    (hH : ∀ h ∈ H, ∃ h' ∈ H, p • h' = h) :
    ∀ n : ℕ, n ≠ 0 → ∀ t ∈ H, (∃ k : ℕ, p ^ k • t = 0) →
      ∃ t' ∈ H, (∃ k : ℕ, p ^ k • t' = 0) ∧ n • t' = t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn t ht hk
    obtain ⟨k, hk⟩ := hk
    by_cases hpn : p ∣ n
    · obtain ⟨m, rfl⟩ := hpn
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hm0 : m ≠ 0 := fun h => hn (by rw [h, Nat.mul_zero])
      have hmlt : m < p * m := by nlinarith [Nat.pos_of_ne_zero hm0]
      obtain ⟨h', hh', hph'⟩ := hH t ht
      have hk' : p ^ (k + 1) • h' = 0 := by
        rw [pow_succ', mul_nsmul, hph', hk]
      obtain ⟨t'', ht'', hk'', hmt⟩ := ih m hmlt hm0 h' hh' ⟨k + 1, hk'⟩
      refine ⟨t'', ht'', hk'', ?_⟩
      rw [Nat.mul_comm, mul_nsmul, hmt, hph']
    · have hcop : Nat.Coprime (p ^ k) n :=
        Nat.Coprime.pow_left k (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hpn)
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      refine ⟨v • t, AddSubgroup.zsmul_mem H ht v, ⟨k, ?_⟩, ?_⟩
      · rw [smul_comm, hk, smul_zero]
      · have h1 : (u * ((p ^ k : ℕ) : ℤ) + v * (n : ℤ)) • t = t := by rw [huv, one_zsmul]
        rw [add_zsmul, mul_zsmul, natCast_zsmul, hk, smul_zero, zero_add, mul_comm, mul_zsmul, natCast_zsmul] at h1
        exact h1

def p487_T (p : ℕ) (A : Type) [AddCommGroup A] (H : AddSubgroup A) : AddSubgroup A where
  carrier := {h | h ∈ H ∧ ∃ k : ℕ, p ^ k • h = 0}
  add_mem' := by
    rintro a b ⟨ha, k1, hk1⟩ ⟨hb, k2, hk2⟩
    refine ⟨H.add_mem ha hb, k1 + k2, ?_⟩
    rw [smul_add, pow_add, mul_nsmul, hk1, smul_zero, mul_comm, mul_nsmul, hk2, smul_zero, add_zero]
  zero_mem' := ⟨H.zero_mem, 0, smul_zero _⟩
  neg_mem' := by
    rintro a ⟨ha, k, hk⟩
    exact ⟨H.neg_mem ha, k, by rw [smul_neg, hk, neg_zero]⟩

theorem p487_T_mem (p : ℕ) (A : Type) [AddCommGroup A] (H : AddSubgroup A) (h : A) :
    h ∈ p487_T p A H ↔ h ∈ H ∧ ∃ k : ℕ, p ^ k • h = 0 := Iff.rfl

theorem p487_a_mp (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A]
    (hA : ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) :
    ∀ H : AddSubgroup A, (∀ h ∈ H, ∃ h' ∈ H, p • h' = h) → ∀ x ∈ H, p • x = 0 → x = 0 := by
  intro H hH x hx hpx
  by_contra hx0
  have hxT : x ∈ p487_T p A H := (p487_T_mem p A H x).mpr ⟨hx, 1, by rw [pow_one]; exact hpx⟩
  have hT : ∀ n : ℕ, n ≠ 0 → ∀ t : ↥(p487_T p A H), ∃ t' : ↥(p487_T p A H), n • t' = t := by
    intro n hn t
    have ht := (p487_T_mem p A H t.1).mp t.2
    obtain ⟨t', ht', hk', hnt⟩ := p487_divT p A H hH n hn t.1 ht.1 ht.2
    refine ⟨⟨t', (p487_T_mem p A H t').mpr ⟨ht', hk'⟩⟩, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul]
    exact hnt
  have hpx' : p • (⟨x, hxT⟩ : ↥(p487_T p A H)) = 0 := by
    refine Subtype.ext ?_
    rw [AddSubgroup.coe_nsmul]
    exact hpx
  have hx0' : (⟨x, hxT⟩ : ↥(p487_T p A H)) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := p487_core p ↥(p487_T p A H) hT ⟨x, hxT⟩ hpx' hx0'
  apply hf
  have h0 := hA ((p487_T p A H).subtype.comp f)
  refine AddMonoidHom.ext (fun q => Subtype.ext ?_)
  exact DFunLike.congr_fun h0 q

def p487_W (p : ℕ) [Fact p.Prime] : AddSubgroup ((ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) ×
    (ℕ →₀ (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup))) where
  carrier := {w | (∀ n : ℕ, p ^ n • w.2 n = 0) ∧ p • w.1 = Finsupp.liftAddHom
    (fun _ : ℕ => AddMonoidHom.id (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)) w.2}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun n => ?_, ?_⟩
    · rw [Prod.snd_add, Finsupp.add_apply, nsmul_add, ha1 n, hb1 n, add_zero]
    · rw [Prod.fst_add, Prod.snd_add, nsmul_add, map_add, ha2, hb2]
  zero_mem' := by
    refine ⟨fun n => ?_, ?_⟩
    · rw [Prod.snd_zero, Finsupp.zero_apply, nsmul_zero]
    · rw [Prod.fst_zero, Prod.snd_zero, nsmul_zero, map_zero]
  neg_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨fun n => ?_, ?_⟩
    · rw [Prod.snd_neg, Finsupp.neg_apply, neg_nsmul, ha1 n, neg_zero]
    · rw [Prod.fst_neg, Prod.snd_neg, neg_nsmul, map_neg, ha2]

theorem p487_W_mem (p : ℕ) [Fact p.Prime] (w : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) ×
    (ℕ →₀ (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup))) :
    w ∈ p487_W p ↔ (∀ n : ℕ, p ^ n • w.2 n = 0) ∧ p • w.1 = Finsupp.liftAddHom
      (fun _ : ℕ => AddMonoidHom.id (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)) w.2 := Iff.rfl

theorem p487_W_hom (p : ℕ) [Fact p.Prime]
    (f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ ↥(p487_W p)) : f = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h2 : ∀ q, (f q).1.2 = 0 := by
    intro q
    refine Finsupp.ext (fun n => ?_)
    obtain ⟨q', rfl⟩ := p487_div p (p ^ n) (pow_ne_zero n hp0) q
    rw [map_nsmul, AddSubgroup.coe_nsmul, Prod.smul_snd, Finsupp.smul_apply, Finsupp.zero_apply]
    exact ((p487_W_mem p (f q').1).mp (f q').2).1 n
  refine AddMonoidHom.ext (fun q => Subtype.ext ?_)
  obtain ⟨q', rfl⟩ := p487_div p p hp0 q
  have h3 := ((p487_W_mem p (f q').1).mp (f q').2).2
  rw [h2 q', map_zero] at h3
  rw [map_nsmul, AddSubgroup.coe_nsmul, AddMonoidHom.zero_apply, AddSubgroup.coe_zero]
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, h3, Prod.fst_zero]
  · rw [Prod.smul_snd, h2 q', nsmul_zero, Prod.snd_zero]

theorem p487_b (p : ℕ) [Fact p.Prime] :
    ∃ (A : Type) (_ : AddCommGroup A),
      (∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ∧
      ∃ x : A, (∀ n : ℕ, ∃ y : A, p ^ n • y = x) ∧ p • x = 0 ∧ x ≠ 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hc : ((QuotientAddGroup.mk ((p : ℚ_[p])⁻¹), 0) : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) ×
      (ℕ →₀ (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup))) ∈ p487_W p := by
    refine (p487_W_mem p _).mpr ⟨fun n => ?_, ?_⟩
    · show p ^ n • (0 : ℕ →₀ (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)) n = 0
      rw [Finsupp.zero_apply, nsmul_zero]
    · show p • (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹) : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) =
        Finsupp.liftAddHom (fun _ : ℕ => AddMonoidHom.id (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)) 0
      rw [p487_c_smul, map_zero]
  refine ⟨↥(p487_W p), (p487_W p).toAddCommGroup, p487_W_hom p, ⟨_, hc⟩, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨t, ht⟩ := p487_div p (p ^ n) (pow_ne_zero n hp0) (QuotientAddGroup.mk ((p : ℚ_[p])⁻¹))
    have hy : ((t, Finsupp.single n (p • t)) : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) ×
        (ℕ →₀ (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup))) ∈ p487_W p := by
      refine (p487_W_mem p _).mpr ⟨fun m => ?_, ?_⟩
      · show p ^ m • (Finsupp.single n (p • t)) m = 0
        rw [Finsupp.single_apply]
        by_cases hmn : n = m
        · rw [if_pos hmn, ← hmn, ← mul_nsmul, mul_comm, mul_nsmul, ht, p487_c_smul]
        · rw [if_neg hmn, nsmul_zero]
      · show p • t = Finsupp.liftAddHom (fun _ : ℕ => AddMonoidHom.id (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup))
          (Finsupp.single n (p • t))
        rw [Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul]
    refine Prod.ext ?_ ?_
    · exact ht
    · show p ^ n • Finsupp.single n (p • t) = 0
      rw [Finsupp.smul_single, ← mul_nsmul, mul_comm, mul_nsmul, ht, p487_c_smul, Finsupp.single_zero]
  · refine Subtype.ext ?_
    rw [AddSubgroup.coe_nsmul]
    exact Prod.ext (p487_c_smul p) (nsmul_zero p)
  · intro h
    exact p487_c_ne p (congrArg (fun w : ↥(p487_W p) => w.1.1) h)

end Mo292341Corrected

open OMA.S_mo_292341 Mo292341Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_292341.main := by
  intro p _
  refine ⟨p487_first p, fun A _ => ⟨p487_a_mp p A, p487_a_mpr p A⟩, ?_⟩
  intro hall
  obtain ⟨A, _, hf, x, hdiv, hpx, hx0⟩ := p487_b p
  exact hx0 ((hall A).mp hf x hdiv hpx)
