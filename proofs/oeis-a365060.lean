import OMAStatements.S_oeis_a365060

import Mathlib

/-!
# A365060 is a permutation of the integers ≥ 2

Write s_n = sopf(a(n)); a(n+1) is the least positive m, not among a(1..n), with gcd(m, s_n) > 1.
0. All terms are ≥ 2, so s_n ≥ 2, the set of candidates is non-empty and a(n+1) is its least element. The
   sequence is injective, hence eventually above any bound.
1. Key lemma: if a prime p divides s_n for infinitely many n, then every positive multiple x of p is a term
   (otherwise x is a candidate at each such n, so a(n+1) ≤ x infinitely often).
2. Parity: s_n is even for infinitely many n. Suppose s_n is odd for n ≥ N; let W ≥ 3 bound a(1..N+1), r > W a
   prime, and W·r < a(n) from some index N1 on. No x > W with sopf(x) even is a term. For n ≥ N1 every prime
   q | s_n is > W (else q·r is an unused candidate below a(n+1)), and a(n+1) is q or 2q for such a q (3q is an
   unused candidate). A term q is followed by 2q, and a term 2q by q' or 2q' with a prime q' | q + 2. For the
   least prime m with a late term 2m this forces q' = m + 2 and then m + 4 to be primes: impossible modulo 3.
3. So every positive even number is a term. For an odd prime p, Dirichlet's theorem gives arbitrarily large
   primes r with p | r + 2; 2r is a term and sopf(2r) = r + 2, so p divides s_n infinitely often and every
   positive multiple of p is a term.
4. Every m ≥ 2 is a multiple of a prime; with step 0 this is the bijection.
-/

namespace OeisA365060Corrected
open OMA.S_oeis_a365060

/-! ### Module 1: bookkeeping between `a`, `terms`, `next` -/

theorem p366_a_one : OMA.S_oeis_a365060.a 1 = 2 := rfl

theorem p366_a_succ (k : ℕ) : OMA.S_oeis_a365060.a (k + 2) =
    sInf {m : ℕ | 0 < m ∧ m ∉ OMA.S_oeis_a365060.terms k ∧
      1 < Nat.gcd m (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (k + 1)))} := rfl

theorem p366_terms_succ (k : ℕ) : OMA.S_oeis_a365060.terms (k + 1) =
    OMA.S_oeis_a365060.a (k + 2) :: OMA.S_oeis_a365060.terms k := rfl

theorem p366_mem_terms (k x : ℕ) :
    x ∈ OMA.S_oeis_a365060.terms k ↔ ∃ i, i ≤ k ∧ OMA.S_oeis_a365060.a (i + 1) = x := by
  induction k with
  | zero =>
    have h0 : OMA.S_oeis_a365060.terms 0 = [2] := rfl
    rw [h0, List.mem_singleton]
    constructor
    · intro h
      exact ⟨0, le_refl 0, by rw [h]; exact p366_a_one⟩
    · rintro ⟨i, hi, h⟩
      have hi0 : i = 0 := by omega
      subst hi0
      rw [← h]
      exact p366_a_one.symm
  | succ k ih =>
    rw [p366_terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨k + 1, le_refl _, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (k + 1) with h1 | h1
      · exact Or.inr ⟨i, by omega, h⟩
      · have hi1 : i = k + 1 := by omega
        subst hi1
        exact Or.inl h.symm

theorem p366_list_bound (l : List ℕ) : ∃ B, ∀ x ∈ l, x < B := by
  induction l with
  | nil => exact ⟨0, fun x hx => absurd hx List.not_mem_nil⟩
  | cons y l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (y + 1), ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · subst h
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hB x h) (le_max_left _ _)

/-! ### Module 2: `sopf` -/

theorem p366_two_le_sopf (n : ℕ) (hn : 2 ≤ n) : 2 ≤ OMA.S_oeis_a365060.sopf n := by
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hmem : Nat.minFac n ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, Nat.minFac_dvd n, by omega⟩
  have h1 : Nat.minFac n ≤ ∑ p ∈ n.primeFactors, p :=
    Finset.single_le_sum (f := fun p => p) (fun i _ => Nat.zero_le i) hmem
  exact le_trans hp.two_le h1

theorem p366_sopf_prime (q : ℕ) (hq : q.Prime) : OMA.S_oeis_a365060.sopf q = q := by
  unfold OMA.S_oeis_a365060.sopf
  rw [Nat.Prime.primeFactors hq, Finset.sum_singleton]

theorem p366_sopf_mul (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    OMA.S_oeis_a365060.sopf (q * r) = q + r := by
  unfold OMA.S_oeis_a365060.sopf
  rw [Nat.primeFactors_mul hq.ne_zero hr.ne_zero, Nat.Prime.primeFactors hq,
    Nat.Prime.primeFactors hr, Finset.sum_union (Finset.disjoint_singleton.2 hne),
    Finset.sum_singleton, Finset.sum_singleton]

/-! ### Module 3: the specification of `a (k + 2)`, injectivity, escape -/

theorem p366_nonempty (k : ℕ) (h : 2 ≤ OMA.S_oeis_a365060.a (k + 1)) :
    ({m : ℕ | 0 < m ∧ m ∉ OMA.S_oeis_a365060.terms k ∧
      1 < Nat.gcd m (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (k + 1)))}).Nonempty := by
  obtain ⟨B, hB⟩ := p366_list_bound (OMA.S_oeis_a365060.terms k)
  have hs := p366_two_le_sopf _ h
  refine ⟨OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (k + 1)) * (B + 1), ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by omega) (by omega)
  · intro hmem
    have h1 := hB _ hmem
    nlinarith
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega

theorem p366_spec_aux (k : ℕ) (h : 2 ≤ OMA.S_oeis_a365060.a (k + 1)) :
    0 < OMA.S_oeis_a365060.a (k + 2) ∧
    OMA.S_oeis_a365060.a (k + 2) ∉ OMA.S_oeis_a365060.terms k ∧
    1 < Nat.gcd (OMA.S_oeis_a365060.a (k + 2))
      (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (k + 1))) :=
  Nat.sInf_mem (p366_nonempty k h)

theorem p366_two_le (k : ℕ) : 2 ≤ OMA.S_oeis_a365060.a (k + 1) := by
  induction k with
  | zero => exact le_of_eq p366_a_one.symm
  | succ k ih =>
    obtain ⟨h0, -, hg⟩ := p366_spec_aux k ih
    show 2 ≤ OMA.S_oeis_a365060.a (k + 2)
    by_contra hlt
    have h1 : OMA.S_oeis_a365060.a (k + 2) = 1 := by omega
    rw [h1, Nat.gcd_one_left] at hg
    omega

theorem p366_spec (k : ℕ) :
    0 < OMA.S_oeis_a365060.a (k + 2) ∧
    OMA.S_oeis_a365060.a (k + 2) ∉ OMA.S_oeis_a365060.terms k ∧
    1 < Nat.gcd (OMA.S_oeis_a365060.a (k + 2))
      (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (k + 1))) :=
  p366_spec_aux k (p366_two_le k)

theorem p366_le (k m : ℕ) (h0 : 0 < m) (hm : ∀ i, i ≤ k → OMA.S_oeis_a365060.a (i + 1) ≠ m)
    (hg : 1 < Nat.gcd m (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (k + 1)))) :
    OMA.S_oeis_a365060.a (k + 2) ≤ m := by
  rw [p366_a_succ]
  refine Nat.sInf_le ⟨h0, ?_, hg⟩
  intro hmem
  obtain ⟨i, hi, h⟩ := (p366_mem_terms k m).1 hmem
  exact hm i hi h

theorem p366_ne_of_lt (i j : ℕ) (h : i < j) :
    OMA.S_oeis_a365060.a (i + 1) ≠ OMA.S_oeis_a365060.a (j + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  intro heq
  exact (p366_spec k).2.1 ((p366_mem_terms k _).2 ⟨i, by omega, heq⟩)

theorem p366_inj (i j : ℕ) (h : OMA.S_oeis_a365060.a (i + 1) = OMA.S_oeis_a365060.a (j + 1)) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (p366_ne_of_lt i j h1)
  · exact h1
  · exact absurd h.symm (p366_ne_of_lt j i h1)

theorem p366_escape (K : ℕ) : ∃ N, ∀ n, N ≤ n → K < OMA.S_oeis_a365060.a (n + 1) := by
  have hfin : ((fun n => OMA.S_oeis_a365060.a (n + 1)) ⁻¹' (Set.Iic K)).Finite :=
    Set.Finite.preimage (fun i _ j _ h => p366_inj i j h) (Set.finite_Iic K)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hcon
  have h1 : n ≤ N := hN (show OMA.S_oeis_a365060.a (n + 1) ∈ Set.Iic K from Nat.le_of_not_lt hcon)
  omega

theorem p366_bound (N : ℕ) : ∃ W, 3 ≤ W ∧ ∀ i, i ≤ N → OMA.S_oeis_a365060.a (i + 1) ≤ W := by
  induction N with
  | zero =>
    refine ⟨3, le_refl 3, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_of_eq_of_le p366_a_one (by norm_num)
  | succ N ih =>
    obtain ⟨W, hW3, hW⟩ := ih
    refine ⟨max W (OMA.S_oeis_a365060.a (N + 2)), le_trans hW3 (le_max_left _ _), fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · exact le_trans (hW i (by omega)) (le_max_left _ _)
    · have hi1 : i = N + 1 := by omega
      subst hi1
      exact le_max_right _ _

/-! ### Module 4: the key lemma -/

theorem p366_gcd_gt (p x s : ℕ) (hp : p.Prime) (hx : p ∣ x) (hs : p ∣ s) (h0 : 0 < x) :
    1 < Nat.gcd x s := by
  have h1 : p ∣ Nat.gcd x s := Nat.dvd_gcd hx hs
  have h2 : 0 < Nat.gcd x s := Nat.gcd_pos_of_pos_left s h0
  have h3 := Nat.le_of_dvd h2 h1
  have h4 := hp.two_le
  omega

theorem p366_key (p : ℕ) (hp : p.Prime)
    (hinf : ∀ M, ∃ n, M ≤ n ∧ p ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)))
    (x : ℕ) (h0 : 0 < x) (hx : p ∣ x) : ∃ n, OMA.S_oeis_a365060.a (n + 1) = x := by
  by_contra hcon
  obtain ⟨N, hN⟩ := p366_escape x
  obtain ⟨n, hn, hdvd⟩ := hinf N
  have h1 := p366_le n x h0 (fun i _ h => hcon ⟨i, h⟩) (p366_gcd_gt p x _ hp hx hdvd h0)
  have h2 : x < OMA.S_oeis_a365060.a (n + 2) := hN (n + 1) (by omega)
  omega

/-! ### Module 5: parity - `sopf (a n)` is even infinitely often -/

/-- The context of the parity argument: from index `N` on all `sopf (a n)` are odd. -/
structure p366_Ctx (N W r N1 : ℕ) : Prop where
  odd : ∀ n, N ≤ n → ¬ 2 ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1))
  w3 : 3 ≤ W
  wb : ∀ i, i ≤ N → OMA.S_oeis_a365060.a (i + 1) ≤ W
  rp : r.Prime
  rgt : W < r
  nn : N ≤ N1
  big : ∀ n, N1 ≤ n → W * r < OMA.S_oeis_a365060.a (n + 1)

theorem p366_star {N W r N1 : ℕ} (c : p366_Ctx N W r N1) (x : ℕ) (hx : W < x)
    (he : 2 ∣ OMA.S_oeis_a365060.sopf x) (n : ℕ) : OMA.S_oeis_a365060.a (n + 1) ≠ x := by
  intro h
  rcases Nat.lt_or_ge n N with h1 | h1
  · have h2 := c.wb n (by omega)
    omega
  · exact c.odd n h1 (by rw [h]; exact he)

theorem p366_big_prime {N W r N1 : ℕ} (c : p366_Ctx N W r N1) (n : ℕ) (hn : N1 ≤ n) (q : ℕ)
    (hq : q.Prime) (hd : q ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1))) : W < q := by
  by_contra hle
  have hodd := c.odd n (le_trans c.nn hn)
  have hrgt := c.rgt
  have hw3 := c.w3
  have hq2 : q ≠ 2 := fun h => hodd (h ▸ hd)
  have hqo : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
  have hro : r % 2 = 1 := (c.rp.eq_two_or_odd).resolve_left (by omega)
  have hs : OMA.S_oeis_a365060.sopf (q * r) = q + r := p366_sopf_mul q r hq c.rp (by omega)
  have hq2le := hq.two_le
  have hbig : W < q * r := by nlinarith
  have hnot := p366_star c (q * r) hbig (by rw [hs]; omega)
  have hpos : 0 < q * r := Nat.mul_pos hq.pos c.rp.pos
  have h1 := p366_le n (q * r) hpos (fun i _ => hnot i)
    (p366_gcd_gt q (q * r) _ hq (Dvd.intro _ rfl) hd hpos)
  have h2 : W * r < OMA.S_oeis_a365060.a (n + 2) := c.big (n + 1) (by omega)
  have h3 : q * r ≤ W * r := Nat.mul_le_mul_right r (Nat.le_of_not_lt hle)
  omega

theorem p366_shape {N W r N1 : ℕ} (c : p366_Ctx N W r N1) (n : ℕ) (hn : N1 ≤ n) :
    ∃ q, q.Prime ∧ W < q ∧ q ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)) ∧
      (OMA.S_oeis_a365060.a (n + 2) = q ∨ OMA.S_oeis_a365060.a (n + 2) = 2 * q) := by
  obtain ⟨h0, -, hg⟩ := p366_spec n
  have hqp : (Nat.minFac (Nat.gcd (OMA.S_oeis_a365060.a (n + 2))
      (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1))))).Prime :=
    Nat.minFac_prime (by omega)
  have hqg := Nat.minFac_dvd (Nat.gcd (OMA.S_oeis_a365060.a (n + 2))
      (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1))))
  have hqa := dvd_trans hqg (Nat.gcd_dvd_left _ _)
  have hqs := dvd_trans hqg (Nat.gcd_dvd_right _ _)
  generalize Nat.minFac (Nat.gcd (OMA.S_oeis_a365060.a (n + 2))
      (OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)))) = q at hqp hqa hqs
  have hW := p366_big_prime c n hn q hqp hqs
  have hw3 := c.w3
  have hqo : q % 2 = 1 := (hqp.eq_two_or_odd).resolve_left (by omega)
  have hs : OMA.S_oeis_a365060.sopf (3 * q) = 3 + q :=
    p366_sopf_mul 3 q Nat.prime_three hqp (by omega)
  have hnot := p366_star c (3 * q) (by omega) (by rw [hs]; omega)
  have h1 := p366_le n (3 * q) (by omega) (fun i _ => hnot i)
    (p366_gcd_gt q (3 * q) _ hqp (Dvd.intro_left _ rfl) hqs (by omega))
  have h2 : OMA.S_oeis_a365060.a (n + 2) ≠ 3 * q := hnot (n + 1)
  obtain ⟨e, he⟩ := hqa
  refine ⟨q, hqp, hW, hqs, ?_⟩
  have he3 : e < 3 := by
    by_contra hge
    have h4 : q * 3 ≤ q * e := Nat.mul_le_mul_left q (Nat.le_of_not_lt hge)
    omega
  interval_cases e
  · omega
  · left; omega
  · right; omega

theorem p366_prime_step {N W r N1 : ℕ} (c : p366_Ctx N W r N1) (n : ℕ) (hn : N1 ≤ n) (q : ℕ)
    (hq : q.Prime) (h : OMA.S_oeis_a365060.a (n + 1) = q) :
    OMA.S_oeis_a365060.a (n + 2) = 2 * q := by
  obtain ⟨q', hq', -, hd, hor⟩ := p366_shape c n hn
  rw [h, p366_sopf_prime q hq] at hd
  have heq : q' = q := (Nat.prime_dvd_prime_iff_eq hq' hq).1 hd
  rw [heq] at hor
  rcases hor with h1 | h1
  · exact absurd (h.trans h1.symm) (p366_ne_of_lt n (n + 1) (by omega))
  · exact h1

theorem p366_reach {N W r N1 : ℕ} (c : p366_Ctx N W r N1) (n : ℕ) (hn : N1 ≤ n) :
    ∃ q, q.Prime ∧ W < q ∧ q ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)) ∧
      ∃ n', N1 ≤ n' ∧ OMA.S_oeis_a365060.a (n' + 1) = 2 * q := by
  obtain ⟨q, hq, hW, hd, hor⟩ := p366_shape c n hn
  refine ⟨q, hq, hW, hd, ?_⟩
  rcases hor with h1 | h1
  · exact ⟨n + 2, by omega, p366_prime_step c (n + 1) (by omega) q hq h1⟩
  · exact ⟨n + 1, by omega, h1⟩

/-- `q` is a prime above `W` such that `2 * q` is a term at an index `≥ N1 + 1`. -/
def p366_T (W N1 q : ℕ) : Prop :=
  q.Prime ∧ W < q ∧ ∃ n, N1 ≤ n ∧ OMA.S_oeis_a365060.a (n + 1) = 2 * q

theorem p366_T_exists {N W r N1 : ℕ} (c : p366_Ctx N W r N1) : ∃ q, p366_T W N1 q := by
  obtain ⟨q, hq, hW, -, h⟩ := p366_reach c N1 (le_refl _)
  exact ⟨q, hq, hW, h⟩

theorem p366_T_step {N W r N1 : ℕ} (c : p366_Ctx N W r N1) (q : ℕ) (hT : p366_T W N1 q) :
    ∃ q', p366_T W N1 q' ∧ q' ∣ q + 2 := by
  obtain ⟨hq, hW, n, hn, hn2⟩ := hT
  have hw3 := c.w3
  obtain ⟨q', hq', hW', hd, h⟩ := p366_reach c n hn
  rw [hn2, p366_sopf_mul 2 q Nat.prime_two hq (by omega), Nat.add_comm] at hd
  exact ⟨q', ⟨hq', hW', h⟩, hd⟩

theorem p366_div_fact (m d c : ℕ) (hm : m % 2 = 1) (hc : c = 2 ∨ c = 4) (hmc : c < m)
    (hd : d ∣ m + c) (hle : m ≤ d) : d = m + c := by
  obtain ⟨k, hk⟩ := hd
  have hk3 : k < 3 := by
    by_contra hge
    have h4 : d * 3 ≤ d * k := Nat.mul_le_mul_left d (Nat.le_of_not_lt hge)
    omega
  interval_cases k
  · rcases hc with h | h <;> omega
  · rcases hc with h | h <;> omega
  · rcases hc with h | h <;> omega

theorem p366_no_ctx {N W r N1 : ℕ} (c : p366_Ctx N W r N1) : False := by
  classical
  have hex := p366_T_exists c
  obtain ⟨hT, hmin⟩ : p366_T W N1 (Nat.find hex) ∧ ∀ q, p366_T W N1 q → Nat.find hex ≤ q :=
    ⟨Nat.find_spec hex, fun q hq => Nat.find_min' hex hq⟩
  generalize Nat.find hex = m at hT hmin
  have hw3 := c.w3
  have hmp := hT.1
  have hmW := hT.2.1
  have hmo : m % 2 = 1 := (hmp.eq_two_or_odd).resolve_left (by omega)
  obtain ⟨q1, hT1, hd1⟩ := p366_T_step c m hT
  have e1 : q1 = m + 2 := p366_div_fact m q1 2 hmo (Or.inl rfl) (by omega) hd1 (hmin q1 hT1)
  rw [e1] at hT1
  obtain ⟨q2, hT2, hd2⟩ := p366_T_step c (m + 2) hT1
  have hd2' : q2 ∣ m + 4 := hd2
  have e2 : q2 = m + 4 := p366_div_fact m q2 4 hmo (Or.inr rfl) (by omega) hd2' (hmin q2 hT2)
  rw [e2] at hT2
  have hp2 := hT1.1
  have hp4 := hT2.1
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  · have h6 : 3 ∣ m + 2 := by omega
    have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).1 h6
    omega
  · have h6 : 3 ∣ m + 4 := by omega
    have h5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp4).1 h6
    omega

theorem p366_even_inf (M : ℕ) :
    ∃ n, M ≤ n ∧ 2 ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)) := by
  by_contra hcon
  obtain ⟨W, hW3, hW⟩ := p366_bound M
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (W + 1)
  obtain ⟨N1, hN1⟩ := p366_escape (W * r)
  exact p366_no_ctx (N := M) (W := W) (r := r) (N1 := max N1 M)
    ⟨fun n hn hd => hcon ⟨n, hn, hd⟩, hW3, hW, hrp, hr, le_max_right _ _,
      fun n hn => hN1 n (le_trans (le_max_left _ _) hn)⟩

/-! ### Module 6: odd primes (Dirichlet) -/

theorem p366_odd_inf (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (M : ℕ) :
    ∃ n, M ≤ n ∧ p ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)) := by
  obtain ⟨B, -, hB⟩ := p366_bound M
  have h3 : 3 ≤ p := by
    have h4 := hp.two_le
    omega
  have hcop : Nat.Coprime (p - 2) p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h4 := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨r, hrB, hrp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B + 2) hp.ne_zero hcop
  have hdvd : p ∣ r + 2 := by
    have h1 : Nat.ModEq p (r + 2) (p - 2 + 2) := Nat.ModEq.add_right 2 hmod
    have h2 : p - 2 + 2 = p := by omega
    rw [h2] at h1
    exact (Nat.modEq_zero_iff_dvd).1 (h1.trans ((Nat.modEq_zero_iff_dvd).2 (dvd_refl p)))
  obtain ⟨n, hn⟩ := p366_key 2 Nat.prime_two p366_even_inf (2 * r) (by omega) (Dvd.intro _ rfl)
  refine ⟨n, ?_, ?_⟩
  · by_contra hlt
    have h4 := hB n (by omega)
    omega
  · rw [hn, p366_sopf_mul 2 r Nat.prime_two hrp (by omega), Nat.add_comm]
    exact hdvd

end OeisA365060Corrected

open OMA.S_oeis_a365060 OeisA365060Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a365060.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn1 : 1 ≤ n := hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact p366_two_le k
  · intro n hn n' hn' h
    have hn1 : 1 ≤ n := hn
    have hn1' : 1 ≤ n' := hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [p366_inj k k' h]
  · intro m hm
    have hm2 : 2 ≤ m := hm
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hinf : ∀ M, ∃ n, M ≤ n ∧
        Nat.minFac m ∣ OMA.S_oeis_a365060.sopf (OMA.S_oeis_a365060.a (n + 1)) := by
      by_cases h2 : Nat.minFac m = 2
      · rw [h2]
        exact p366_even_inf
      · exact p366_odd_inf _ hp h2
    obtain ⟨n, hn⟩ := p366_key _ hp hinf m (by omega) (Nat.minFac_dvd m)
    exact ⟨n + 1, Nat.le_add_left 1 n, hn⟩
