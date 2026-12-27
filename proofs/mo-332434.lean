import OMAStatements.S_mo_332434

import Mathlib

/-!
# Resolving sets of binary Hamming graphs with about 2d / log₂ d landmarks

The construction (Lindström's parity-submask method) is from a comment by ckpxgfnksd-max in issue 235859.
Landmarks are indexed by the masks 0..m; columns by pairs (r, b) with 1 ≤ r ≤ m and b a set bit of r, and with
V(r, b) the set bits of r up to b. The entry of landmark a in column (r, b) is true iff bits(a) ∩ bits(r) is an
even-size subset of V(r, b). If x ≠ y had equal distances to all landmarks, take a column where they differ
whose mask r has the most bits. The alternating sum over the submasks of r of the distance equations kills
every column of another mask (some bit of r is missing from it) and leaves a signed sum of the powers
2^|V(r, b)| over the differing columns of mask r, which is nonzero because the exponents are distinct.
The instance: m = 252, d = 1000 = 250 * 4, capacity 1002. The first conjunct (3m+1 landmarks) is a finite check
per block.
-/

namespace Mo332434Corrected
open OMA.S_mo_332434

-- MODULE 1: the present main (3m + 1 landmarks)
theorem p444_key : ∀ a b c d a' b' c' d' : Bool,
    ((if a = OMA.S_mo_332434.mask 0 0 then 0 else 1) + (if b = OMA.S_mo_332434.mask 0 1 then 0 else 1) +
        (if c = OMA.S_mo_332434.mask 0 2 then 0 else 1) + (if d = OMA.S_mo_332434.mask 0 3 then 0 else 1) +
        ((if a' = false then 0 else 1) + (if b' = false then 0 else 1) + (if c' = false then 0 else 1) +
          (if d' = false then 0 else 1)) =
      (if a' = OMA.S_mo_332434.mask 0 0 then 0 else 1) + (if b' = OMA.S_mo_332434.mask 0 1 then 0 else 1) +
        (if c' = OMA.S_mo_332434.mask 0 2 then 0 else 1) + (if d' = OMA.S_mo_332434.mask 0 3 then 0 else 1) +
        ((if a = false then 0 else 1) + (if b = false then 0 else 1) + (if c = false then 0 else 1) +
          (if d = false then 0 else 1))) →
    ((if a = OMA.S_mo_332434.mask 1 0 then 0 else 1) + (if b = OMA.S_mo_332434.mask 1 1 then 0 else 1) +
        (if c = OMA.S_mo_332434.mask 1 2 then 0 else 1) + (if d = OMA.S_mo_332434.mask 1 3 then 0 else 1) +
        ((if a' = false then 0 else 1) + (if b' = false then 0 else 1) + (if c' = false then 0 else 1) +
          (if d' = false then 0 else 1)) =
      (if a' = OMA.S_mo_332434.mask 1 0 then 0 else 1) + (if b' = OMA.S_mo_332434.mask 1 1 then 0 else 1) +
        (if c' = OMA.S_mo_332434.mask 1 2 then 0 else 1) + (if d' = OMA.S_mo_332434.mask 1 3 then 0 else 1) +
        ((if a = false then 0 else 1) + (if b = false then 0 else 1) + (if c = false then 0 else 1) +
          (if d = false then 0 else 1))) →
    ((if a = OMA.S_mo_332434.mask 2 0 then 0 else 1) + (if b = OMA.S_mo_332434.mask 2 1 then 0 else 1) +
        (if c = OMA.S_mo_332434.mask 2 2 then 0 else 1) + (if d = OMA.S_mo_332434.mask 2 3 then 0 else 1) +
        ((if a' = false then 0 else 1) + (if b' = false then 0 else 1) + (if c' = false then 0 else 1) +
          (if d' = false then 0 else 1)) =
      (if a' = OMA.S_mo_332434.mask 2 0 then 0 else 1) + (if b' = OMA.S_mo_332434.mask 2 1 then 0 else 1) +
        (if c' = OMA.S_mo_332434.mask 2 2 then 0 else 1) + (if d' = OMA.S_mo_332434.mask 2 3 then 0 else 1) +
        ((if a = false then 0 else 1) + (if b = false then 0 else 1) + (if c = false then 0 else 1) +
          (if d = false then 0 else 1))) →
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  decide

theorem p444_blk (b b' : OMA.S_mo_332434.Block)
    (h : ∀ j : Fin 3, OMA.S_mo_332434.differences b (OMA.S_mo_332434.mask j) +
        OMA.S_mo_332434.differences b' (fun _ => false) =
      OMA.S_mo_332434.differences b' (OMA.S_mo_332434.mask j) +
        OMA.S_mo_332434.differences b (fun _ => false)) : b = b' := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [OMA.S_mo_332434.differences, Fin.sum_univ_four] at h0 h1 h2
  obtain ⟨e0, e1, e2, e3⟩ := p444_key _ _ _ _ _ _ _ _ h0 h1 h2
  funext k
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem p444_split {m : ℕ} (x : OMA.S_mo_332434.Word m) (i : Fin m) (j : Fin 3) :
    OMA.S_mo_332434.distance x (OMA.S_mo_332434.landmark (some (i, j))) +
        OMA.S_mo_332434.differences (x i) (fun _ => false) =
      OMA.S_mo_332434.distance x (OMA.S_mo_332434.landmark none) +
        OMA.S_mo_332434.differences (x i) (OMA.S_mo_332434.mask j) := by
  have hA := Finset.sum_erase_add Finset.univ (fun b => OMA.S_mo_332434.differences (x b)
    ((OMA.S_mo_332434.landmark (some (i, j)) : OMA.S_mo_332434.Word m) b)) (Finset.mem_univ i)
  have hB := Finset.sum_erase_add Finset.univ (fun b => OMA.S_mo_332434.differences (x b)
    ((OMA.S_mo_332434.landmark none : OMA.S_mo_332434.Word m) b)) (Finset.mem_univ i)
  have hc : ∑ b ∈ Finset.univ.erase i, OMA.S_mo_332434.differences (x b)
      ((OMA.S_mo_332434.landmark (some (i, j)) : OMA.S_mo_332434.Word m) b) =
      ∑ b ∈ Finset.univ.erase i, OMA.S_mo_332434.differences (x b)
        ((OMA.S_mo_332434.landmark none : OMA.S_mo_332434.Word m) b) := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hne := Finset.ne_of_mem_erase hb
    show OMA.S_mo_332434.differences (x b) (if b = i then OMA.S_mo_332434.mask j else fun _ => false) =
      OMA.S_mo_332434.differences (x b) (fun _ => false)
    rw [if_neg hne]
  have e1 : (OMA.S_mo_332434.landmark (some (i, j)) : OMA.S_mo_332434.Word m) i = OMA.S_mo_332434.mask j := by
    show (if i = i then OMA.S_mo_332434.mask j else fun _ => false) = OMA.S_mo_332434.mask j
    rw [if_pos rfl]
  have e2 : (OMA.S_mo_332434.landmark none : OMA.S_mo_332434.Word m) i = fun _ => false := rfl
  rw [hc] at hA
  simp only [e1, e2] at hA hB
  unfold OMA.S_mo_332434.distance
  rw [← hA, ← hB]
  ring

theorem p444_old (m : ℕ) : Function.Injective (fun x : OMA.S_mo_332434.Word m =>
    fun a : Option (Fin m × Fin 3) => OMA.S_mo_332434.distance x (OMA.S_mo_332434.landmark a)) := by
  intro x y h
  have h0 : OMA.S_mo_332434.distance x (OMA.S_mo_332434.landmark none) =
      OMA.S_mo_332434.distance y (OMA.S_mo_332434.landmark none) := congrFun h none
  have hs : ∀ i j, OMA.S_mo_332434.distance x (OMA.S_mo_332434.landmark (some (i, j))) =
      OMA.S_mo_332434.distance y (OMA.S_mo_332434.landmark (some (i, j))) := fun i j => congrFun h (some (i, j))
  funext i
  apply p444_blk
  intro j
  have a1 := p444_split x i j
  have a2 := p444_split y i j
  have a3 := hs i j
  omega

-- MODULE 2: the set of binary digit positions of a number
def p444_bits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

theorem p444_bits_sum (n : ℕ) : ∑ i ∈ p444_bits n, 2 ^ i = n :=
  Finset.sum_toFinset_bitIndices_two_pow n

theorem p444_bits_inj {a b : ℕ} (h : p444_bits a = p444_bits b) : a = b :=
  calc a = ∑ i ∈ p444_bits a, 2 ^ i := (p444_bits_sum a).symm
    _ = ∑ i ∈ p444_bits b, 2 ^ i := by rw [h]
    _ = b := p444_bits_sum b

theorem p444_bits_sub {r : ℕ} {S : Finset ℕ} (h : S ⊆ p444_bits r) : ∃ s, s ≤ r ∧ p444_bits s = S := by
  refine ⟨∑ i ∈ S, 2 ^ i, ?_, Finset.toFinset_bitIndices_sum_two_pow S⟩
  have h1 := Finset.sum_le_sum_of_subset (f := fun i : ℕ => 2 ^ i) h
  rw [p444_bits_sum] at h1
  exact h1

theorem p444_digits (n : ℕ) : (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.digits_zero, Nat.bitIndices_zero]
      rfl
    · have h := ih (n / 2) (Nat.div_lt_self hn one_lt_two)
      rw [Nat.digits_def' one_lt_two hn, List.sum_cons, h]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · have e : n = 2 * (n / 2) := by omega
        have e2 : n.bitIndices.length = (n / 2).bitIndices.length := by
          conv_lhs => rw [e, Nat.bitIndices_two_mul, List.length_map]
        omega
      · have e : n = 2 * (n / 2) + 1 := by omega
        have e2 : n.bitIndices.length = (n / 2).bitIndices.length + 1 := by
          conv_lhs => rw [e, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
        omega

theorem p444_bits_card (n : ℕ) : (Nat.digits 2 n).sum = (p444_bits n).card := by
  rw [p444_bits, List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  exact p444_digits n

-- MODULE 3: alternating sums over the subsets of a finite set
theorem p444_toggle (R : Finset ℕ) (e : ℕ) (he : e ∈ R) (g : Finset ℕ → ℤ)
    (hg : ∀ S, S ⊆ R.erase e → g (insert e S) = g S) :
    ∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card * g S = 0 := by
  have hR : insert e (R.erase e) = R := Finset.insert_erase he
  rw [← hR, Finset.sum_powerset_insert (Finset.notMem_erase e R), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro S hS
  have hS' := Finset.mem_powerset.mp hS
  have hne : e ∉ S := fun h => Finset.notMem_erase e R (hS' h)
  rw [Finset.card_insert_of_notMem hne, hg S hS', pow_succ]
  ring

theorem p444_even (V : Finset ℕ) (hV : V.Nonempty) :
    ∑ S ∈ V.powerset, (if Even S.card then (2 : ℤ) else 0) = 2 ^ V.card := by
  have h1 := Finset.sum_powerset_neg_one_pow_card_of_nonempty hV
  have h2 : ∑ _S ∈ V.powerset, (1 : ℤ) = 2 ^ V.card := by
    rw [Finset.sum_const, Finset.card_powerset]
    simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h3 : ∑ S ∈ V.powerset, (if Even S.card then (2 : ℤ) else 0) =
      ∑ S ∈ V.powerset, ((1 : ℤ) + (-1) ^ S.card) := by
    refine Finset.sum_congr rfl ?_
    intro S _
    by_cases h : Even S.card
    · rw [if_pos h, Even.neg_one_pow h]
      norm_num
    · rw [if_neg h, Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]
      norm_num
  rw [h3, Finset.sum_add_distrib, h1, h2, add_zero]

theorem p444_cancel (R T V : Finset ℕ) (e : ℕ) (he : e ∈ R) (heT : e ∉ T) :
    ∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card * (2 * (if S ∩ T ⊆ V ∧ Even (S ∩ T).card then 1 else 0) - 1) = 0 := by
  refine p444_toggle R e he (fun S => 2 * (if S ∩ T ⊆ V ∧ Even (S ∩ T).card then 1 else 0) - 1) ?_
  intro S _
  rw [Finset.insert_inter_of_notMem heT]

theorem p444_same (R V : Finset ℕ) (hV : V ⊆ R) (hne : V.Nonempty) :
    ∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card * (2 * (if S ∩ R ⊆ V ∧ Even (S ∩ R).card then 1 else 0) - 1) =
      2 ^ V.card := by
  have h1 := Finset.sum_powerset_neg_one_pow_card_of_nonempty (hne.mono hV)
  have step1 : ∀ S ∈ R.powerset,
      (-1 : ℤ) ^ S.card * (2 * (if S ∩ R ⊆ V ∧ Even (S ∩ R).card then 1 else 0) - 1) =
        (if S ⊆ V ∧ Even S.card then (2 : ℤ) else 0) - (-1) ^ S.card := by
    intro S hS
    rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]
    by_cases h : S ⊆ V ∧ Even S.card
    · rw [if_pos h, if_pos h, Even.neg_one_pow h.2]
      norm_num
    · rw [if_neg h, if_neg h]
      ring
  rw [Finset.sum_congr rfl step1, Finset.sum_sub_distrib, h1, sub_zero, ← p444_even V hne]
  have h2 := Finset.sum_subset (Finset.powerset_mono.mpr hV)
    (f := fun S => if S ⊆ V ∧ Even S.card then (2 : ℤ) else 0)
    (fun S _ hS => if_neg (fun h => hS (Finset.mem_powerset.mpr h.1)))
  rw [← h2]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  by_cases h : Even S.card
  · rw [if_pos h, if_pos ⟨hsub, h⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

-- MODULE 4: a signed sum of powers of two with a strictly smallest exponent is not zero
theorem p444_twoadic {ι : Type*} [DecidableEq ι] (F : Finset ι) (σ : ι → ℤ) (v : ι → ℕ) (k0 : ι) (hk0 : k0 ∈ F)
    (hσ : σ k0 = 1 ∨ σ k0 = -1) (h : ∀ k ∈ F, k ≠ k0 → v k0 < v k) :
    ∑ k ∈ F, σ k * 2 ^ v k ≠ 0 := by
  intro h0
  rw [← Finset.sum_erase_add F _ hk0] at h0
  have hd : (2 : ℤ) ^ (v k0 + 1) ∣ ∑ k ∈ F.erase k0, σ k * 2 ^ v k := by
    refine Finset.dvd_sum ?_
    intro k hk
    have hlt := h k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)) _
  have hd2 : (2 : ℤ) ^ (v k0 + 1) ∣ σ k0 * 2 ^ v k0 := by
    have e : σ k0 * 2 ^ v k0 = -(∑ k ∈ F.erase k0, σ k * 2 ^ v k) := by linarith
    rw [e]
    exact (dvd_neg).mpr hd
  obtain ⟨q, hq⟩ := hd2
  have hpos : (2 : ℤ) ^ v k0 ≠ 0 := pow_ne_zero _ two_ne_zero
  have e2 : (2 : ℤ) ^ v k0 * σ k0 = 2 ^ v k0 * (2 * q) := by
    rw [mul_comm, hq, pow_succ]
    ring
  have e3 : σ k0 = 2 * q := mul_left_cancel₀ hpos e2
  rcases hσ with h1 | h1 <;> omega

-- MODULE 5: the difference of two Hamming distances as a signed sum over the positions where the words differ
def p444_sg {d : ℕ} (x : Fin d → Bool) (k : Fin d) : ℤ := if x k = true then -1 else 1

theorem p444_ham {d : ℕ} (x y l : Fin d → Bool) :
    (hammingDist x l : ℤ) - (hammingDist y l : ℤ) =
      ∑ k ∈ Finset.univ.filter (fun k => x k ≠ y k), p444_sg x k * (2 * (if l k = true then 1 else 0) - 1) := by
  unfold hammingDist p444_sg
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro k _
  generalize x k = a
  generalize y k = b
  generalize l k = c
  cases a <;> cases b <;> cases c <;> rfl

-- MODULE 6: m + 1 landmarks resolve every binary Hamming graph of dimension at most the sum of the digit sums of 1..m
def p444_ind (S : Finset ℕ) (p : ℕ × ℕ) : ℤ :=
  2 * (if S ∩ p444_bits p.1 ⊆ (p444_bits p.1).filter (fun i => i ≤ p.2) ∧ Even (S ∩ p444_bits p.1).card
    then 1 else 0) - 1

def p444_ent (S : Finset ℕ) (p : ℕ × ℕ) : Bool :=
  decide (S ∩ p444_bits p.1 ⊆ (p444_bits p.1).filter (fun i => i ≤ p.2) ∧ Even (S ∩ p444_bits p.1).card)

theorem p444_ind_ent (S : Finset ℕ) (p : ℕ × ℕ) :
    2 * (if p444_ent S p = true then (1 : ℤ) else 0) - 1 = p444_ind S p := by
  unfold p444_ent p444_ind
  simp only [decide_eq_true_eq]

theorem p444_cancel2 (R : Finset ℕ) (p : ℕ × ℕ) (e : ℕ) (he : e ∈ R) (heT : e ∉ p444_bits p.1) :
    ∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card * p444_ind S p = 0 :=
  p444_cancel R (p444_bits p.1) ((p444_bits p.1).filter (fun i => i ≤ p.2)) e he heT

theorem p444_same2 (p : ℕ × ℕ) (hp : p.2 ∈ p444_bits p.1) :
    ∑ S ∈ (p444_bits p.1).powerset, (-1 : ℤ) ^ S.card * p444_ind S p =
      2 ^ ((p444_bits p.1).filter (fun i => i ≤ p.2)).card :=
  p444_same (p444_bits p.1) ((p444_bits p.1).filter (fun i => i ≤ p.2)) (Finset.filter_subset _ _)
    ⟨p.2, Finset.mem_filter.mpr ⟨hp, le_refl _⟩⟩

theorem p444_cols (m d : ℕ) (hd : d ≤ ∑ r ∈ Finset.Icc 1 m, (Nat.digits 2 r).sum) :
    ∃ c : Fin d → ℕ × ℕ, Function.Injective c ∧ ∀ k, (c k).1 ≤ m ∧ (c k).2 ∈ p444_bits (c k).1 := by
  have hT : d ≤ ((Finset.Icc 1 m).sigma (fun r => p444_bits r)).card := by
    rw [Finset.card_sigma]
    simp only [p444_bits_card] at hd
    exact hd
  have hcard : Fintype.card (Fin d) ≤
      Fintype.card (↥((Finset.Icc 1 m).sigma (fun r => p444_bits r))) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hT
  obtain ⟨col⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun k => Equiv.sigmaEquivProd ℕ ℕ (col k).1, ?_, ?_⟩
  · intro a b hab
    exact col.injective (Subtype.val_injective ((Equiv.sigmaEquivProd ℕ ℕ).injective hab))
  · intro k
    have hmem := Finset.mem_sigma.mp (col k).2
    exact ⟨(Finset.mem_Icc.mp hmem.1).2, hmem.2⟩

theorem p444_core (m d : ℕ) (c : Fin d → ℕ × ℕ) (hc : Function.Injective c) (hc1 : ∀ k, (c k).1 ≤ m)
    (hc2 : ∀ k, (c k).2 ∈ p444_bits (c k).1) :
    Function.Injective (fun x : Fin d → Bool => fun a : Fin (m + 1) =>
      hammingDist x (fun k => p444_ent (p444_bits a.val) (c k))) := by
  intro x y hxy
  by_contra hne
  have hG : ∀ a : ℕ, a ≤ m → ∑ k ∈ Finset.univ.filter (fun k => x k ≠ y k),
      p444_sg x k * p444_ind (p444_bits a) (c k) = 0 := by
    intro a ha
    have h1 : hammingDist x (fun k => p444_ent (p444_bits a) (c k)) =
        hammingDist y (fun k => p444_ent (p444_bits a) (c k)) := congrFun hxy ⟨a, Nat.lt_succ_of_le ha⟩
    have h2 := p444_ham x y (fun k => p444_ent (p444_bits a) (c k))
    rw [h1, sub_self] at h2
    simp only [p444_ind_ent] at h2
    exact h2.symm
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin d), D = Finset.univ.filter (fun k => x k ≠ y k) := ⟨_, rfl⟩
  rw [← hDdef] at hG
  have hD : D.Nonempty := by
    by_contra h
    apply hne
    funext k
    by_contra hk
    exact h ⟨k, by rw [hDdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨ks, hks, hmax⟩ := Finset.exists_max_image D (fun k => (p444_bits (c k).1).card) hD
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (c ks).1 := ⟨_, rfl⟩
  have hGS : ∀ S ∈ (p444_bits r).powerset, ∑ k ∈ D, p444_sg x k * p444_ind S (c k) = 0 := by
    intro S hS
    obtain ⟨s, hs, rfl⟩ := p444_bits_sub (Finset.mem_powerset.mp hS)
    exact hG s (le_trans hs (hr ▸ hc1 ks))
  have hsum : ∑ S ∈ (p444_bits r).powerset, ∑ k ∈ D, (-1 : ℤ) ^ S.card * (p444_sg x k * p444_ind S (c k)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro S hS
    rw [← Finset.mul_sum, hGS S hS, mul_zero]
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ k ∈ D, ∑ S ∈ (p444_bits r).powerset, (-1 : ℤ) ^ S.card * (p444_sg x k * p444_ind S (c k)) =
      if (c k).1 = r then p444_sg x k * 2 ^ ((p444_bits r).filter (fun i => i ≤ (c k).2)).card else 0 := by
    intro k hk
    have hcomm : ∀ S ∈ (p444_bits r).powerset, (-1 : ℤ) ^ S.card * (p444_sg x k * p444_ind S (c k)) =
        p444_sg x k * ((-1 : ℤ) ^ S.card * p444_ind S (c k)) := fun S _ => by ring
    rw [Finset.sum_congr rfl hcomm, ← Finset.mul_sum]
    by_cases hkr : (c k).1 = r
    · rw [if_pos hkr]
      have h3 := p444_same2 (c k) (hc2 k)
      rw [hkr] at h3
      rw [h3]
    · rw [if_neg hkr]
      have hnsub : ¬ p444_bits r ⊆ p444_bits (c k).1 := by
        intro hsub
        have hle := hmax k hk
        rw [← hr] at hle
        exact hkr (p444_bits_inj (Finset.eq_of_subset_of_card_le hsub hle)).symm
      obtain ⟨e, he, heT⟩ := Finset.not_subset.mp hnsub
      rw [p444_cancel2 (p444_bits r) (c k) e he heT, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter] at hsum
  have hDr : (D.filter (fun k => (c k).1 = r)).Nonempty := ⟨ks, Finset.mem_filter.mpr ⟨hks, hr.symm⟩⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ (fun k => (c k).2) hDr
  refine p444_twoadic _ (p444_sg x) (fun k => ((p444_bits r).filter (fun i => i ≤ (c k).2)).card) k0 hk0 ?_ ?_ hsum
  · unfold p444_sg
    by_cases h : x k0 = true
    · right
      exact if_pos h
    · left
      exact if_neg h
  · intro k hk hnek
    have hkr := (Finset.mem_filter.mp hk).2
    have hk0r := (Finset.mem_filter.mp hk0).2
    have hle := hmin k hk
    have hlt : (c k0).2 < (c k).2 := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (hc (Prod.ext (hkr.trans hk0r.symm) h.symm)) hnek
    apply Finset.card_lt_card
    have hsub : (p444_bits r).filter (fun i => i ≤ (c k0).2) ⊆ (p444_bits r).filter (fun i => i ≤ (c k).2) := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi'.1, le_trans hi'.2 hle⟩
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨(c k).2, Finset.mem_filter.mpr ⟨hkr ▸ hc2 k, le_refl _⟩, ?_⟩
    intro hmem
    have h4 := (Finset.mem_filter.mp hmem).2
    omega

theorem p444_general (m d : ℕ) (hd : d ≤ ∑ r ∈ Finset.Icc 1 m, (Nat.digits 2 r).sum) :
    ∃ L : Fin (m + 1) → (Fin d → Bool),
      Function.Injective (fun x : Fin d → Bool => fun a : Fin (m + 1) => hammingDist x (L a)) := by
  obtain ⟨c, hc, hc12⟩ := p444_cols m d hd
  exact ⟨fun a => fun k => p444_ent (p444_bits a.val) (c k), p444_core m d c hc (fun k => (hc12 k).1) (fun k => (hc12 k).2)⟩

-- MODULE 7: the instance for words of 250 blocks (dimension 1000)
theorem p444_dist_ham (m : ℕ) (w : OMA.S_mo_332434.Word m) (z : Fin (m * 4) → Bool) :
    OMA.S_mo_332434.distance w (fun i k => z (finProdFinEquiv (i, k))) =
      hammingDist (fun q : Fin (m * 4) => w (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) z := by
  unfold OMA.S_mo_332434.distance OMA.S_mo_332434.differences hammingDist
  rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  simp only [Equiv.symm_apply_apply]
  by_cases h : w i k = z (finProdFinEquiv (i, k))
  · rw [if_pos h, if_neg (not_not.mpr h)]
  · rw [if_neg h, if_pos h]

theorem p444_cap : 250 * 4 ≤ ∑ r ∈ Finset.Icc 1 252, (Nat.digits 2 r).sum := by
  decide +kernel

theorem p444_inst : ∃ L : Fin 253 → OMA.S_mo_332434.Word 250,
    Function.Injective (fun x : OMA.S_mo_332434.Word 250 => fun a : Fin 253 => OMA.S_mo_332434.distance x (L a)) := by
  obtain ⟨L, hL⟩ := p444_general 252 (250 * 4) p444_cap
  refine ⟨fun a => fun i k => L a (finProdFinEquiv (i, k)), ?_⟩
  intro x y hxy
  have h1 : (fun q : Fin (250 * 4) => x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) =
      (fun q : Fin (250 * 4) => y (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) := by
    apply hL
    funext a
    have h2 := congrFun hxy a
    simp only [p444_dist_ham] at h2
    exact h2
  funext i k
  have h3 := congrFun h1 (finProdFinEquiv (i, k))
  simp only [Equiv.symm_apply_apply] at h3
  exact h3

end Mo332434Corrected

open OMA.S_mo_332434 Mo332434Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_332434.main := by
  exact ⟨p444_old, p444_general, p444_inst⟩
