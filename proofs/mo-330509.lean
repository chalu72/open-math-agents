import OMAStatements.S_mo_330509

import Mathlib

/-!
# Least and greatest colour class for odd circulant graphs

The family, the values and the construction are from a comment by ckpxgfnksd-max in issue 240517.
Bounds: a colour class is a matching, so it has at most (n - 1) / 2 edges; the graph has at least n k edges,
so a class has at least n k - 2 k (n - 1) / 2 = k edges, and if one class has at most k edges then every
other class has (n - 1) / 2.
Colouring: the edge {u, v} with u + v = 0 gets the extra colour (these are the edges {s/2, -s/2}, at most k
of them); any other edge with generator s gets one of two private colours of s according to the parity of
the position of the edge on the cycle of s.
The first part is the handshake identity.
-/

namespace Mo330509Corrected
open OMA.S_mo_330509

-- MODULE 1: handshake identity, matching bound, sum over the colour classes, arithmetic
theorem p453_hand (n : ℕ) (G : SimpleGraph (Fin n)) (h : ∀ v, vertexDegree G v = 1) : 2 * edgeCount G = n := by
  classical
  unfold edgeCount
  unfold vertexDegree at h
  have hs := G.sum_degrees_eq_twice_card_edges
  have h1 : ∑ v : Fin n, G.degree v = n := by
    have h2 : ∑ v : Fin n, G.degree v = ∑ _v : Fin n, 1 := Finset.sum_congr rfl (fun v _ => by convert h v)
    rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h1] at hs
  convert hs.symm

theorem p453_matching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : ∀ e ∈ M, e ∈ G.edgeSet) (hdis : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ ∃ v, v ∈ e₁ ∧ v ∈ e₂) :
    2 * M.card ≤ Fintype.card V := by
  have h1 : (M.biUnion (fun e => e.toFinset)).card = ∑ e ∈ M, (e.toFinset).card :=
    Finset.card_biUnion (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr (fun v hv1 hv2 =>
      hdis e₁ h₁ e₂ h₂ hne ⟨v, Sym2.mem_toFinset.mp hv1, Sym2.mem_toFinset.mp hv2⟩))
  have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he =>
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM e he))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
  have h3 := Finset.card_le_univ (M.biUnion (fun e => e.toFinset))
  omega

theorem p453_cls {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : ℕ) (f : Sym2 V → Fin c)
    (j : Fin c) : ∃ M : Finset (Sym2 V), {e | e ∈ G.edgeSet ∧ f e = j} = (M : Set (Sym2 V)) ∧
      ∀ e, e ∈ M ↔ (e ∈ G.edgeSet ∧ f e = j) := by
  classical
  refine ⟨Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ f e = j), ?_, ?_⟩
  · ext e
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ e, h⟩, fun h => h.2⟩
  · intro e
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ e, h⟩⟩

theorem p453_upper {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : ℕ) (f : Sym2 V → Fin c)
    (hf : ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) → f e₁ ≠ f e₂) (j : Fin c) :
    2 * {e | e ∈ G.edgeSet ∧ f e = j}.ncard ≤ Fintype.card V := by
  obtain ⟨M, hM1, hM2⟩ := p453_cls G c f j
  rw [hM1, Set.ncard_coe_finset]
  refine p453_matching G M (fun e he => ((hM2 e).mp he).1) ?_
  intro e₁ h₁ e₂ h₂ hne hv
  exact hf e₁ ((hM2 e₁).mp h₁).1 e₂ ((hM2 e₂).mp h₂).1 hne hv (((hM2 e₁).mp h₁).2.trans ((hM2 e₂).mp h₂).2.symm)

theorem p453_fiber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : ℕ) (f : Sym2 V → Fin c) :
    ∑ j, {e | e ∈ G.edgeSet ∧ f e = j}.ncard = G.edgeSet.ncard := by
  classical
  obtain ⟨EF, hEF⟩ : ∃ EF : Finset (Sym2 V), ∀ e, e ∈ EF ↔ e ∈ G.edgeSet :=
    ⟨Finset.univ.filter (fun e => e ∈ G.edgeSet), fun e => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ e, h⟩⟩⟩
  have h1 : G.edgeSet = (EF : Set (Sym2 V)) := by
    ext e
    rw [Finset.mem_coe]
    exact (hEF e).symm
  have h2 : ∀ j : Fin c, {e | e ∈ G.edgeSet ∧ f e = j} = ((EF.filter (fun e => f e = j) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro j
    ext e
    rw [Finset.mem_coe, Finset.mem_filter, hEF]
    exact Iff.rfl
  calc ∑ j, {e | e ∈ G.edgeSet ∧ f e = j}.ncard = ∑ j, (EF.filter (fun e => f e = j)).card :=
        Finset.sum_congr rfl (fun j _ => by rw [h2 j, Set.ncard_coe_finset])
    _ = EF.card := (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))).symm
    _ = G.edgeSet.ncard := ((congrArg Set.ncard h1).trans (Set.ncard_coe_finset EF)).symm

theorem p453_arith1 (k h : ℕ) (N : Fin (2 * k + 1) → ℕ) (hN : ∀ j, N j ≤ h) (hsum : (2 * h + 1) * k ≤ ∑ j, N j)
    (i : Fin (2 * k + 1)) : k ≤ N i := by
  have h1 := Finset.add_sum_erase Finset.univ N (Finset.mem_univ i)
  have h2 : ∑ x ∈ Finset.univ.erase i, N x ≤ (Finset.univ.erase i).card • h :=
    Finset.sum_le_card_nsmul (Finset.univ.erase i) N h (fun j _ => hN j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    smul_eq_mul] at h2
  have h3 : (2 * h + 1) * k = 2 * k * h + k := by ring
  omega

theorem p453_arith2 (k h : ℕ) (hk : 0 < k) (N : Fin (2 * k + 1) → ℕ) (hN : ∀ j, N j ≤ h)
    (hsum : (2 * h + 1) * k ≤ ∑ j, N j) (i j : Fin (2 * k + 1)) (hij : i ≠ j) (hi : N i ≤ k) : h ≤ N j := by
  obtain ⟨c, hc⟩ : ∃ c, 2 * k = c + 1 := ⟨2 * k - 1, by omega⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨fun e => hij e.symm, Finset.mem_univ j⟩
  have h1 := Finset.add_sum_erase Finset.univ N (Finset.mem_univ i)
  have h1' := Finset.add_sum_erase (Finset.univ.erase i) N hj
  have h2 : ∑ x ∈ (Finset.univ.erase i).erase j, N x ≤ ((Finset.univ.erase i).erase j).card • h :=
    Finset.sum_le_card_nsmul ((Finset.univ.erase i).erase j) N h (fun j _ => hN j)
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  have h4 : 2 * k + 1 - 1 - 1 = c := by omega
  rw [h4] at h2
  have h3 : (2 * h + 1) * k = (c + 1) * h + k := by
    rw [← hc]
    ring
  have h5 : (c + 1) * h = c * h + h := by ring
  omega

-- MODULE 2: the explicit colouring of the circulant graph and its properness
def p453_gen {n : ℕ} (S : Finset (ZMod n)) (u v : ZMod n) : ZMod n :=
  if v - u ∈ S then v - u else if u - v ∈ S then u - v else 0

noncomputable def p453_idx {n : ℕ} (S : Finset (ZMod n)) (s : ZMod n) : ℕ :=
  if h : s ∈ S then ((S.equivFin ⟨s, h⟩ : Fin S.card) : ℕ) else 0

noncomputable def p453_g {n : ℕ} (S : Finset (ZMod n)) (u v : ZMod n) : ℕ :=
  if u + v = 0 then 2 * S.card
  else 2 * p453_idx S (p453_gen S u v) + ((u + v) * (2 * p453_gen S u v)⁻¹).val % 2

theorem p453_gen_symm {n : ℕ} (S : Finset (ZMod n)) (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) (u v : ZMod n) :
    p453_gen S u v = p453_gen S v u := by
  unfold p453_gen
  by_cases h1 : v - u ∈ S
  · have h2 : u - v ∉ S := by
      have h := (hS _ h1).2
      rw [neg_sub] at h
      exact h
    rw [if_pos h1, if_neg h2, if_pos h1]
  · by_cases h2 : u - v ∈ S
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

theorem p453_g_symm {n : ℕ} (S : Finset (ZMod n)) (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) (u v : ZMod n) :
    p453_g S u v = p453_g S v u := by
  unfold p453_g
  rw [p453_gen_symm S hS u v, add_comm u v]

theorem p453_gen_adj {n : ℕ} (S : Finset (ZMod n)) (w x : ZMod n)
    (hadj : (SimpleGraph.circulantGraph (S : Set (ZMod n))).Adj w x) :
    p453_gen S w x ∈ S ∧ (x = w + p453_gen S w x ∨ x = w - p453_gen S w x) := by
  rw [SimpleGraph.circulantGraph_adj] at hadj
  unfold p453_gen
  by_cases h1 : x - w ∈ S
  · rw [if_pos h1]
    exact ⟨h1, Or.inl (by ring)⟩
  · rw [if_neg h1]
    have h2 : w - x ∈ S := by
      rcases hadj.2 with h | h
      · exact Finset.mem_coe.mp h
      · exact absurd (Finset.mem_coe.mp h) h1
    rw [if_pos h2]
    exact ⟨h2, Or.inr (by ring)⟩

theorem p453_idx_lt {n : ℕ} (S : Finset (ZMod n)) (s : ZMod n) (h : s ∈ S) : p453_idx S s < S.card := by
  unfold p453_idx
  rw [dif_pos h]
  exact Fin.is_lt _

theorem p453_idx_inj {n : ℕ} (S : Finset (ZMod n)) (s t : ZMod n) (hs : s ∈ S) (ht : t ∈ S)
    (h : p453_idx S s = p453_idx S t) : s = t := by
  unfold p453_idx at h
  rw [dif_pos hs, dif_pos ht] at h
  have h1 := S.equivFin.injective (Fin.ext h)
  exact congrArg Subtype.val h1

theorem p453_two {n : ℕ} (hodd : Odd n) : IsUnit (2 : ZMod n) := by
  have h := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  rw [Nat.cast_ofNat] at h
  exact h

theorem p453_inv {n : ℕ} (hodd : Odd n) (s : ZMod n) (hs : IsUnit s) : (2 * s) * (2 * s)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ((p453_two hodd).mul hs)

theorem p453_par {n : ℕ} (hn : 1 < n) (t : ZMod n) (h1 : t + 1 ≠ 0) : t.val % 2 ≠ (t + 1).val % 2 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hfact : Fact (1 < n) := ⟨hn⟩
  have hv : (t + 1).val = (t.val + 1) % n := by rw [ZMod.val_add, ZMod.val_one]
  have hlt := ZMod.val_lt t
  have hne : t.val + 1 ≠ n := by
    intro h
    apply h1
    rw [← ZMod.val_eq_zero, hv, h, Nat.mod_self]
  have hlt2 : t.val + 1 < n := by omega
  rw [hv, Nat.mod_eq_of_lt hlt2]
  omega

theorem p453_tau {n : ℕ} (w x y s i : ZMod n) (hc : 2 * s * i = 1) (hx : x = w + s) (hy : y = w - s) :
    (w + x) * i = (w + y) * i + 1 := by
  subst hx hy
  linear_combination hc

theorem p453_proper_core {n : ℕ} (S : Finset (ZMod n)) (hodd : Odd n) (hn : 1 < n)
    (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) (w x y : ZMod n)
    (hx : (SimpleGraph.circulantGraph (S : Set (ZMod n))).Adj w x)
    (hy : (SimpleGraph.circulantGraph (S : Set (ZMod n))).Adj w y) (hxy : x ≠ y) :
    p453_g S w x % (2 * S.card + 1) ≠ p453_g S w y % (2 * S.card + 1) := by
  obtain ⟨hs1, hx'⟩ := p453_gen_adj S w x hx
  obtain ⟨hs2, hy'⟩ := p453_gen_adj S w y hy
  have i1 := p453_idx_lt S _ hs1
  have i2 := p453_idx_lt S _ hs2
  have m1 := Nat.mod_lt ((w + x) * (2 * p453_gen S w x)⁻¹).val (by norm_num : 0 < 2)
  have m2 := Nat.mod_lt ((w + y) * (2 * p453_gen S w y)⁻¹).val (by norm_num : 0 < 2)
  have lx : 2 * p453_idx S (p453_gen S w x) + ((w + x) * (2 * p453_gen S w x)⁻¹).val % 2 < 2 * S.card + 1 := by
    omega
  have ly : 2 * p453_idx S (p453_gen S w y) + ((w + y) * (2 * p453_gen S w y)⁻¹).val % 2 < 2 * S.card + 1 := by
    omega
  have lk : 2 * S.card < 2 * S.card + 1 := by omega
  by_cases hx0 : w + x = 0
  · by_cases hy0 : w + y = 0
    · exact absurd (by linear_combination hx0 - hy0 : x = y) hxy
    · have gx : p453_g S w x = 2 * S.card := by
        unfold p453_g
        rw [if_pos hx0]
      have gy : p453_g S w y = 2 * p453_idx S (p453_gen S w y) + ((w + y) * (2 * p453_gen S w y)⁻¹).val % 2 := by
        unfold p453_g
        rw [if_neg hy0]
      rw [gx, gy, Nat.mod_eq_of_lt lk, Nat.mod_eq_of_lt ly]
      omega
  · have gx : p453_g S w x = 2 * p453_idx S (p453_gen S w x) + ((w + x) * (2 * p453_gen S w x)⁻¹).val % 2 := by
      unfold p453_g
      rw [if_neg hx0]
    by_cases hy0 : w + y = 0
    · have gy : p453_g S w y = 2 * S.card := by
        unfold p453_g
        rw [if_pos hy0]
      rw [gx, gy, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt lk]
      omega
    · have gy : p453_g S w y = 2 * p453_idx S (p453_gen S w y) + ((w + y) * (2 * p453_gen S w y)⁻¹).val % 2 := by
        unfold p453_g
        rw [if_neg hy0]
      rw [gx, gy, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly]
      intro heq
      have hidx : p453_idx S (p453_gen S w x) = p453_idx S (p453_gen S w y) := by omega
      have hpar : ((w + x) * (2 * p453_gen S w x)⁻¹).val % 2 = ((w + y) * (2 * p453_gen S w y)⁻¹).val % 2 := by omega
      have hgen := p453_idx_inj S _ _ hs1 hs2 hidx
      rw [← hgen] at hy' hpar
      have hc := p453_inv hodd _ (hS _ hs1).1
      have hnz : ∀ z : ZMod n, z ≠ 0 → z * (2 * p453_gen S w x)⁻¹ ≠ 0 := by
        intro z hz h0
        apply hz
        have e : z = z * (2 * p453_gen S w x)⁻¹ * (2 * p453_gen S w x) := by linear_combination (-z) * hc
        rw [e, h0, zero_mul]
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact hxy (hx'.trans hy'.symm)
      · have e : (w + x) * (2 * p453_gen S w x)⁻¹ = (w + y) * (2 * p453_gen S w x)⁻¹ + 1 :=
          p453_tau w x y _ _ hc hx' hy'
        rw [e] at hpar
        have h1 := hnz _ hx0
        rw [e] at h1
        exact p453_par hn _ h1 hpar.symm
      · have e : (w + y) * (2 * p453_gen S w x)⁻¹ = (w + x) * (2 * p453_gen S w x)⁻¹ + 1 :=
          p453_tau w y x _ _ hc hy' hx'
        rw [e] at hpar
        have h1 := hnz _ hy0
        rw [e] at h1
        exact p453_par hn _ h1 hpar
      · exact hxy (hx'.trans hy'.symm)

noncomputable def p453_c {n : ℕ} (S : Finset (ZMod n)) (u v : ZMod n) : Fin (2 * S.card + 1) :=
  ⟨p453_g S u v % (2 * S.card + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

noncomputable def p453_f {n : ℕ} (S : Finset (ZMod n)) (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) :
    Sym2 (ZMod n) → Fin (2 * S.card + 1) :=
  Sym2.lift ⟨p453_c S, fun u v => Fin.ext (congrArg (fun t => t % (2 * S.card + 1)) (p453_g_symm S hS u v))⟩

theorem p453_f_mk {n : ℕ} (S : Finset (ZMod n)) (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) (u v : ZMod n) :
    ((p453_f S hS s(u, v) : Fin (2 * S.card + 1)) : ℕ) = p453_g S u v % (2 * S.card + 1) := rfl

theorem p453_proper {n : ℕ} (S : Finset (ZMod n)) (hodd : Odd n) (hn : 1 < n)
    (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) :
    ∀ e₁ ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet,
      ∀ e₂ ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet,
      e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) → p453_f S hS e₁ ≠ p453_f S hS e₂ := by
  intro e₁ h₁ e₂ h₂ hne hv
  obtain ⟨w, hw1, hw2⟩ := hv
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hw1
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hw2
  rw [SimpleGraph.mem_edgeSet] at h₁ h₂
  have hxy : x ≠ y := fun h => hne (by rw [h])
  intro heq
  have h := congrArg Fin.val heq
  rw [p453_f_mk, p453_f_mk] at h
  exact p453_proper_core S hodd hn hS w x y h₁ h₂ hxy h

-- MODULE 3: the number of edges and the extra colour class
theorem p453_edges {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (hn : 1 < n) (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) :
    n * S.card ≤ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet.ncard := by
  have hfact : Fact (1 < n) := ⟨hn⟩
  have h1 : ((Finset.univ : Finset (ZMod n)) ×ˢ S).card = n * S.card := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card]
  rw [← h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p : ZMod n × ZMod n => s(p.1, p.1 + p.2)) ?_ ?_ (Set.toFinite _)
  · intro p hp
    have hp2 : p.2 ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.circulantGraph_adj]
    refine ⟨?_, Or.inr ?_⟩
    · intro h
      have h0 : p.2 = 0 := by linear_combination -h
      exact (hS _ hp2).1.ne_zero h0
    · rw [add_sub_cancel_left]
      exact Finset.mem_coe.mpr hp2
  · intro p hp q hq h
    have hp2 : p.2 ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
    have hq2 : q.2 ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
    have h' : s(p.1, p.1 + p.2) = s(q.1, q.1 + q.2) := h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2
      exact Prod.ext h1 (add_left_cancel h2)
    · exfalso
      have h3 : q.2 = -p.2 := by linear_combination -h1 + h2
      rw [h3] at hq2
      exact (hS _ hp2).2 hq2

theorem p453_half1 {n : ℕ} (u v s i : ZMod n) (h2 : 2 * i = 1) (h0 : u + v = 0) (hv : v = u + s) :
    s(s * i, -(s * i)) = s(u, v) := by
  have hu : u = -(s * i) := by
    rw [hv] at h0
    linear_combination i * h0 - u * h2
  have hv2 : v = s * i := by
    have hv3 : v = -u := by linear_combination h0
    rw [hv3, hu, neg_neg]
  have e : s(u, v) = s(-(s * i), s * i) := by rw [← hu, ← hv2]
  rw [e, Sym2.eq_swap]

theorem p453_half2 {n : ℕ} (u v s i : ZMod n) (h2 : 2 * i = 1) (h0 : u + v = 0) (hv : v = u - s) :
    s(s * i, -(s * i)) = s(u, v) := by
  have hu : u = s * i := by
    rw [hv] at h0
    linear_combination i * h0 - u * h2
  have hv2 : v = -(s * i) := by
    have hv3 : v = -u := by linear_combination h0
    rw [hv3, hu]
  rw [hv2, hu]

theorem p453_extra {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (hodd : Odd n) (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) :
    {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧
      p453_f S hS e = Fin.last (2 * S.card)}.ncard ≤ S.card := by
  have h2 : (2 : ZMod n) * 2⁻¹ = 1 := ZMod.mul_inv_of_unit _ (p453_two hodd)
  have hsub : {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧
      p453_f S hS e = Fin.last (2 * S.card)} ⊆
      (fun s : ZMod n => s(s * 2⁻¹, -(s * 2⁻¹))) '' (S : Set (ZMod n)) := by
    intro e he
    obtain ⟨he1, he2⟩ := he
    revert he1 he2
    refine Sym2.ind (fun u v => ?_) e
    intro he1 he2
    rw [SimpleGraph.mem_edgeSet] at he1
    have hval := congrArg Fin.val he2
    rw [p453_f_mk, Fin.val_last] at hval
    obtain ⟨hs, hv⟩ := p453_gen_adj S u v he1
    have i1 := p453_idx_lt S _ hs
    have h0 : u + v = 0 := by
      by_contra hne
      have g : p453_g S u v = 2 * p453_idx S (p453_gen S u v) + ((u + v) * (2 * p453_gen S u v)⁻¹).val % 2 := by
        unfold p453_g
        rw [if_neg hne]
      have m1 := Nat.mod_lt ((u + v) * (2 * p453_gen S u v)⁻¹).val (by norm_num : 0 < 2)
      have l : 2 * p453_idx S (p453_gen S u v) + ((u + v) * (2 * p453_gen S u v)⁻¹).val % 2 < 2 * S.card + 1 := by
        omega
      rw [g, Nat.mod_eq_of_lt l] at hval
      omega
    refine ⟨p453_gen S u v, Finset.mem_coe.mpr hs, ?_⟩
    rcases hv with hv | hv
    · exact p453_half1 u v _ _ h2 h0 hv
    · exact p453_half2 u v _ _ h2 h0 hv
  calc {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧
        p453_f S hS e = Fin.last (2 * S.card)}.ncard
      ≤ ((fun s : ZMod n => s(s * 2⁻¹, -(s * 2⁻¹))) '' (S : Set (ZMod n))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (S : Set (ZMod n)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = S.card := Set.ncard_coe_finset S

-- MODULE 4: the second conjunct
theorem p453_second (n k : ℕ) (S : Finset (ZMod n)) (hodd : Odd n) (hn : 1 < n) (hk : 0 < k) (hcard : S.card = k)
    (hS : ∀ s ∈ S, IsUnit s ∧ -s ∉ S) :
    IsLeast (classSizes (SimpleGraph.circulantGraph (S : Set (ZMod n))) (2 * k + 1)) k ∧
      IsGreatest (classSizes (SimpleGraph.circulantGraph (S : Set (ZMod n))) (2 * k + 1)) ((n - 1) / 2) := by
  subst hcard
  have hnz : NeZero n := ⟨by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, n = 2 * h + 1 := ⟨(n - 1) / 2, by
    obtain ⟨m, hm⟩ := hodd
    omega⟩
  have hh2 : (n - 1) / 2 = h := by omega
  rw [hh2]
  have key : ∀ f : Sym2 (ZMod n) → Fin (2 * S.card + 1),
      (∀ e₁ ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet,
        ∀ e₂ ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet,
        e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) → f e₁ ≠ f e₂) →
      (∀ j, {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧ f e = j}.ncard ≤ h) ∧
      (2 * h + 1) * S.card ≤
        ∑ j, {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧ f e = j}.ncard := by
    intro f hf
    constructor
    · intro j
      have h1 := p453_upper (SimpleGraph.circulantGraph (S : Set (ZMod n))) _ f hf j
      rw [ZMod.card] at h1
      omega
    · rw [p453_fiber, ← hh]
      exact p453_edges S hn hS
  have hfp := p453_proper S hodd hn hS
  have hex := p453_extra S hodd hS
  obtain ⟨kN, kS⟩ := key (p453_f S hS) hfp
  have hlast : {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧
      p453_f S hS e = Fin.last (2 * S.card)}.ncard = S.card :=
    le_antisymm hex (p453_arith1 S.card h
      (fun j => {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧ p453_f S hS e = j}.ncard)
      kN kS (Fin.last (2 * S.card)))
  have hne : Fin.last (2 * S.card) ≠ 0 := by
    intro e
    have h1 := congrArg Fin.val e
    rw [Fin.val_last, Fin.val_zero] at h1
    omega
  refine ⟨⟨⟨p453_f S hS, hfp, Fin.last (2 * S.card), hlast⟩, ?_⟩, ⟨⟨p453_f S hS, hfp, 0, ?_⟩, ?_⟩⟩
  · rintro t ⟨f, hf, i, rfl⟩
    obtain ⟨a, b⟩ := key f hf
    exact p453_arith1 S.card h
      (fun j => {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧ f e = j}.ncard) a b i
  · exact le_antisymm (kN 0) (p453_arith2 S.card h hk
      (fun j => {e | e ∈ (SimpleGraph.circulantGraph (S : Set (ZMod n))).edgeSet ∧ p453_f S hS e = j}.ncard)
      kN kS (Fin.last (2 * S.card)) 0 hne hex)
  · rintro t ⟨f, hf, i, rfl⟩
    exact (key f hf).1 i

end Mo330509Corrected

open OMA.S_mo_330509 Mo330509Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  exact ⟨p453_hand, p453_second⟩
