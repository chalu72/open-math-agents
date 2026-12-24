import OMAStatements.S_oeis_a339979

import Mathlib

/-!
# A339979: if k is a coreful Zumkeller number, then so is 2k

Write C(k) for the set of coreful divisors of k.
* k odd: C(2k) = { 2x : x ∈ C(k) } (`p299_odd`), and doubling every element of both parts of an equal-sum
  partition gives an equal-sum partition (`p299_image`).
* k even: C(2k) = C(k) ∪ { 2x : x ∈ C(k), 2x ∤ k } (`p299_even`). Given an equal-sum partition a ∪ b of C(k),
  let Q x mean 2x ∤ k. Move the elements with Q to the other part and put their doubles on the original side:
  a' = (a without Q) ∪ (b with Q) ∪ 2·(a with Q), and b' likewise with a and b exchanged. Both parts have sum
  Σ(a without Q) + Σ(b with Q) + 2 Σ(a with Q) = Σ(b without Q) + Σ(a with Q) + 2 Σ(b with Q), because
  Σa = Σb (`p299_extend`).
-/

namespace OeisA339979Corrected
open OMA.S_oeis_a339979

theorem p299_two_mul_inj : Function.Injective (fun x : ℕ => 2 * x) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h

theorem p299_pf_two_mul (n : ℕ) (hn : n ≠ 0) :
    (2 * n).primeFactors = insert 2 n.primeFactors := by
  rw [Nat.primeFactors_mul (by norm_num) hn, Nat.Prime.primeFactors Nat.prime_two,
    Finset.insert_eq]

theorem p299_mem_cd (d k : ℕ) :
    d ∈ corefulDivisors k ↔ d ∣ k ∧ k ≠ 0 ∧ d.primeFactors = k.primeFactors := by
  unfold corefulDivisors
  rw [Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- Doubling a coreful divisor of `k` gives a coreful divisor of `2 * k`. -/
theorem p299_double_mem {k x : ℕ} (hk : k ≠ 0) (hx : x ∈ corefulDivisors k) :
    2 * x ∈ corefulDivisors (2 * k) := by
  rw [p299_mem_cd] at hx ⊢
  obtain ⟨h1, _, h3⟩ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hk (Nat.eq_zero_of_zero_dvd h1)
  refine ⟨Nat.mul_dvd_mul_left 2 h1, by omega, ?_⟩
  rw [p299_pf_two_mul x hx0, p299_pf_two_mul k hk, h3]

/-- Every coreful divisor of `2 * k` is even, and its half divides `k`. -/
theorem p299_half {k d : ℕ} (hk : k ≠ 0) (hd : d ∈ corefulDivisors (2 * k)) :
    ∃ x, d = 2 * x ∧ x ∣ k ∧ x ≠ 0 ∧
      insert 2 x.primeFactors = insert 2 k.primeFactors := by
  rw [p299_mem_cd] at hd
  obtain ⟨h1, _, h3⟩ := hd
  rw [p299_pf_two_mul k hk] at h3
  have h2d : 2 ∈ d.primeFactors := by
    rw [h3]
    exact Finset.mem_insert_self 2 _
  obtain ⟨x, rfl⟩ := Nat.dvd_of_mem_primeFactors h2d
  have hx0 : x ≠ 0 := by
    have h0 := (Nat.mem_primeFactors.mp h2d).2.2
    omega
  exact ⟨x, rfl, (Nat.mul_dvd_mul_iff_left Nat.zero_lt_two).mp h1, hx0,
    (p299_pf_two_mul x hx0).symm.trans h3⟩

/-- `k` odd: the coreful divisors of `2 * k` are the doubled coreful divisors of `k`. -/
theorem p299_odd {k : ℕ} (hk : k ≠ 0) (hodd : ¬ 2 ∣ k) :
    corefulDivisors (2 * k) = (corefulDivisors k).image (fun x => 2 * x) := by
  ext d
  rw [Finset.mem_image]
  constructor
  · intro hd
    obtain ⟨x, rfl, hxk, hx0, hpf⟩ := p299_half hk hd
    refine ⟨x, ?_, rfl⟩
    rw [p299_mem_cd]
    have h2x : 2 ∉ x.primeFactors :=
      fun h => hodd (Dvd.dvd.trans (Nat.dvd_of_mem_primeFactors h) hxk)
    have h2k : 2 ∉ k.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
    refine ⟨hxk, hk, ?_⟩
    calc x.primeFactors = (insert 2 x.primeFactors).erase 2 := (Finset.erase_insert h2x).symm
      _ = (insert 2 k.primeFactors).erase 2 := by rw [hpf]
      _ = k.primeFactors := Finset.erase_insert h2k
  · rintro ⟨x, hx, rfl⟩
    exact p299_double_mem hk hx

/-- `k` even: the coreful divisors of `2 * k` are those of `k` together with the doubles of
the coreful divisors `x` of `k` for which `2 * x` does not divide `k`. -/
theorem p299_even {k : ℕ} (hk : k ≠ 0) (hev : 2 ∣ k) :
    corefulDivisors (2 * k) = corefulDivisors k ∪
      ((corefulDivisors k).filter (fun x => ¬ 2 * x ∣ k)).image (fun x => 2 * x) := by
  have h2k : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hev, hk⟩
  have hpf : (2 * k).primeFactors = k.primeFactors := by
    rw [p299_pf_two_mul k hk]
    exact Finset.insert_eq_of_mem h2k
  ext d
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hd
    by_cases hdk : d ∣ k
    · left
      rw [p299_mem_cd] at hd ⊢
      exact ⟨hdk, hk, hd.2.2.trans hpf⟩
    · right
      obtain ⟨x, rfl, hxk, hx0, hins⟩ := p299_half hk hd
      have hx2 : 2 ∣ x := by
        by_contra hodd
        exact hdk (Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd) hev hxk)
      have h2x : 2 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hx2, hx0⟩
      rw [Finset.insert_eq_of_mem h2x, Finset.insert_eq_of_mem h2k] at hins
      refine ⟨x, ?_, rfl⟩
      rw [Finset.mem_filter, p299_mem_cd]
      exact ⟨⟨hxk, hk, hins⟩, hdk⟩
  · rintro (hd | ⟨x, hx, rfl⟩)
    · rw [p299_mem_cd] at hd ⊢
      exact ⟨Dvd.dvd.mul_left hd.1 2, by omega, hd.2.2.trans hpf.symm⟩
    · exact p299_double_mem hk (Finset.mem_filter.mp hx).1

/-- An equal-sum partition of `s` gives one of the doubled set. -/
theorem p299_image {s : Finset ℕ} (h : HasEqualSumPartition s) :
    HasEqualSumPartition (s.image (fun x => 2 * x)) := by
  obtain ⟨a, b, ha, hb, hab, rfl, hsum⟩ := h
  refine ⟨a.image (fun x => 2 * x), b.image (fun x => 2 * x), ha.image _, hb.image _,
    (Finset.disjoint_image p299_two_mul_inj).mpr hab, (Finset.image_union a b).symm, ?_⟩
  rw [Finset.sum_image p299_two_mul_inj.injOn, Finset.sum_image p299_two_mul_inj.injOn,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum]

theorem p299_part_nonempty (a c : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (ha : a.Nonempty) :
    (a.filter (fun x => ¬ Q x) ∪ c ∪ (a.filter Q).image (fun x => 2 * x)).Nonempty := by
  obtain ⟨x, hx⟩ := ha
  by_cases hq : Q x
  · exact ⟨2 * x, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hq⟩))⟩
  · exact ⟨x, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hq⟩))⟩

theorem p299_part_sum (a b : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (hab : Disjoint a b)
    (hQ : ∀ x ∈ a ∪ b, Q x → 2 * x ∉ a ∪ b) :
    ∑ d ∈ a.filter (fun x => ¬ Q x) ∪ b.filter Q ∪ (a.filter Q).image (fun x => 2 * x), d =
      ∑ d ∈ a.filter (fun x => ¬ Q x), d + ∑ d ∈ b.filter Q, d + 2 * ∑ d ∈ a.filter Q, d := by
  have h1 : Disjoint (a.filter (fun x => ¬ Q x)) (b.filter Q) :=
    Finset.disjoint_filter_filter hab
  have h2 : Disjoint (a.filter (fun x => ¬ Q x) ∪ b.filter Q)
      ((a.filter Q).image (fun x => 2 * x)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd'
    have hxa := Finset.mem_filter.mp hx
    refine hQ x (Finset.mem_union_left _ hxa.1) hxa.2 ?_
    rcases Finset.mem_union.mp hd with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
  rw [Finset.sum_union h2, Finset.sum_union h1, Finset.sum_image p299_two_mul_inj.injOn,
    ← Finset.mul_sum]

/-- If doubling the elements of `s` that satisfy `Q` leads outside `s`, an equal-sum partition
of `s` extends to one of `s` together with those doubles: the elements satisfying `Q` change
sides and their doubles stay on the original side. -/
theorem p299_extend (s : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ x ∈ s, Q x → 2 * x ∉ s) (h : HasEqualSumPartition s) :
    HasEqualSumPartition (s ∪ (s.filter Q).image (fun x => 2 * x)) := by
  obtain ⟨a, b, ha, hb, hab, rfl, hsum⟩ := h
  have hQ' : ∀ x ∈ b ∪ a, Q x → 2 * x ∉ b ∪ a := by
    rw [Finset.union_comm b a]
    exact hQ
  have hnab : ∀ y, y ∈ a → y ∈ b → False := fun y h1 h2 => Finset.disjoint_left.mp hab h1 h2
  refine ⟨a.filter (fun x => ¬ Q x) ∪ b.filter Q ∪ (a.filter Q).image (fun x => 2 * x),
    b.filter (fun x => ¬ Q x) ∪ a.filter Q ∪ (b.filter Q).image (fun x => 2 * x),
    p299_part_nonempty a _ Q ha, p299_part_nonempty b _ Q hb, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro d hd hd'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hd hd'
    rcases hd with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨x, ⟨h1, h2⟩, rfl⟩
    · rcases hd' with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨y, ⟨h3, h4⟩, rfl⟩
      · exact hnab d h1 h3
      · exact h2 h4
      · exact hQ y (Finset.mem_union_right _ h3) h4 (Finset.mem_union_left _ h1)
    · rcases hd' with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨y, ⟨h3, h4⟩, rfl⟩
      · exact h4 h2
      · exact hnab d h3 h1
      · exact hQ y (Finset.mem_union_right _ h3) h4 (Finset.mem_union_right _ h1)
    · rcases hd' with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨y, ⟨h3, h4⟩, hy⟩
      · exact hQ x (Finset.mem_union_left _ h1) h2 (Finset.mem_union_right _ h3)
      · exact hQ x (Finset.mem_union_left _ h1) h2 (Finset.mem_union_left _ h3)
      · have hyx : y = x := by omega
        subst hyx
        exact hnab y h1 h3
  · ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨x, ⟨h1, h2⟩, rfl⟩) |
        ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨x, ⟨h1, h2⟩, rfl⟩))
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨x, ⟨Or.inl h1, h2⟩, rfl⟩
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨x, ⟨Or.inr h1, h2⟩, rfl⟩
    · rintro ((h1 | h1) | ⟨x, ⟨h1 | h1, h2⟩, rfl⟩)
      · by_cases hq : Q d
        · exact Or.inr (Or.inl (Or.inr ⟨h1, hq⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hq⟩))
      · by_cases hq : Q d
        · exact Or.inl (Or.inl (Or.inr ⟨h1, hq⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h1, hq⟩))
      · exact Or.inl (Or.inr ⟨x, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, ⟨h1, h2⟩, rfl⟩)
  · rw [p299_part_sum a b Q hab hQ, p299_part_sum b a Q hab.symm hQ']
    have e1 : ∑ d ∈ a.filter Q, d + ∑ d ∈ a.filter (fun x => ¬ Q x), d = ∑ d ∈ a, d :=
      Finset.sum_filter_add_sum_filter_not a Q (fun d => d)
    have e2 : ∑ d ∈ b.filter Q, d + ∑ d ∈ b.filter (fun x => ¬ Q x), d = ∑ d ∈ b, d :=
      Finset.sum_filter_add_sum_filter_not b Q (fun d => d)
    omega

end OeisA339979Corrected

open OMA.S_oeis_a339979 OeisA339979Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a339979.main := by
  intro k hk h
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  unfold IsCorefulZumkeller at h ⊢
  by_cases hev : 2 ∣ k
  · rw [p299_even hk0 hev]
    refine p299_extend (corefulDivisors k) (fun x => ¬ 2 * x ∣ k) ?_ h
    intro x _ hx h2
    exact hx ((p299_mem_cd (2 * x) k).mp h2).1
  · rw [p299_odd hk0 hev]
    exact p299_image h
