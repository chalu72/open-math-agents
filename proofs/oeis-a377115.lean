import OMAStatements.S_oeis_a377115

import Mathlib

/-!
# OEIS A377115: divisibility by every prime, eventually periodic gaps, and the four example blocks (primes 3, 5, 11, 17)

The state of (3 + sqrt 2 + sqrt 3)^n modulo p is a linear state machine; its step is invertible for odd p (norm -8).
A general lemma on `Nat.nth` of an eventually periodic predicate gives the gap statements; the four blocks are
checked on one state period (T = 6, 24, 60, 72).
-/

namespace A377115Corrected
open OMA.S_oeis_a377115


/-! ### General bridge: gaps of `Nat.nth` for an (eventually) periodic predicate. Independent of the sequence. -/

section GapBridge

variable (P : ℕ → Prop) [DecidablePred P]

lemma gb_count_window (n0 T : ℕ) (hper : ∀ k, n0 ≤ k → (P (k + T) ↔ P k)) :
    ∀ x, n0 ≤ x →
      Nat.count P (x + T) = Nat.count P x + (Nat.count P (n0 + T) - Nat.count P n0) := by
  have hmono : Nat.count P n0 ≤ Nat.count P (n0 + T) := Nat.count_monotone P (by omega)
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => omega
  | succ x hx ih =>
    rw [show x + 1 + T = (x + T) + 1 by ring, Nat.count_succ, Nat.count_succ, ih]
    have := hper x hx
    by_cases hPx : P x
    · rw [if_pos (this.mpr hPx), if_pos hPx]; ring
    · rw [if_neg (fun h => hPx (this.mp h)), if_neg hPx]; ring

omit [DecidablePred P] in
lemma gb_infinite (n0 T b : ℕ) (hT : 0 < T) (hper : ∀ k, n0 ≤ k → (P (k + T) ↔ P k))
    (hb : n0 ≤ b) (hPb : P b) : (Set.ofPred P).Infinite := by
  have h : ∀ k : ℕ, n0 ≤ b + k * T ∧ P (b + k * T) := by
    intro k
    induction k with
    | zero => simpa using And.intro hb hPb
    | succ k ih =>
      rw [show b + (k + 1) * T = (b + k * T) + T by ring]
      exact ⟨by omega, (hper _ ih.1).mpr ih.2⟩
  apply Set.infinite_of_injective_forall_mem (f := fun k => b + k * T)
  · intro x y hxy
    have hxy' : b + x * T = b + y * T := hxy
    exact Nat.eq_of_mul_eq_mul_right hT (by omega)
  · intro k
    exact (h k).2

lemma gb_window_pos (hinf : (Set.ofPred P).Infinite) (n0 T : ℕ) (hT : 0 < T)
    (hper : ∀ k, n0 ≤ k → (P (k + T) ↔ P k)) :
    0 < Nat.count P (n0 + T) - Nat.count P n0 := by
  have hwin := gb_count_window P n0 T hper
  by_contra h0
  have hwin' : ∀ x, n0 ≤ x → Nat.count P (x + T) = Nat.count P x := by
    intro x hx
    have := hwin x hx
    omega
  have hbound : ∀ j : ℕ, Nat.count P (n0 + j * T) = Nat.count P n0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n0 + (j + 1) * T = (n0 + j * T) + T by ring, hwin' _ (by omega)]
      exact ih
  have hle : ∀ y, Nat.count P y ≤ Nat.count P n0 := by
    intro y
    calc Nat.count P y ≤ Nat.count P (n0 + y * T) :=
          Nat.count_monotone P (le_trans (Nat.le_mul_of_pos_right y hT) (Nat.le_add_left _ _))
      _ = Nat.count P n0 := hbound y
  have h1 := Nat.count_nth_of_infinite hinf (Nat.count P n0 + 1)
  have h2 := hle (Nat.nth P (Nat.count P n0 + 1))
  omega

lemma gb_nth_shift (hinf : (Set.ofPred P).Infinite) (n0 T : ℕ)
    (hper : ∀ k, n0 ≤ k → (P (k + T) ↔ P k)) :
    ∀ i, n0 ≤ i →
      Nat.nth P (i + (Nat.count P (n0 + T) - Nat.count P n0)) = Nat.nth P i + T := by
  intro i hi
  have hwin := gb_count_window P n0 T hper
  have hx := Nat.nth_mem_of_infinite hinf i
  have hcnt := Nat.count_nth_of_infinite hinf i
  have hge : n0 ≤ Nat.nth P i := le_trans hi ((Nat.nth_strictMono hinf).id_le i)
  have hPT : P (Nat.nth P i + T) := (hper _ hge).mpr hx
  have hcount : Nat.count P (Nat.nth P i + T) =
      i + (Nat.count P (n0 + T) - Nat.count P n0) := by
    rw [hwin _ hge, hcnt]
  rw [← hcount, Nat.nth_count hPT]

/-- Eventually periodic predicate, true infinitely often: the gaps of `Nat.nth` are eventually periodic. -/
lemma gb_gaps_eventually (hinf : (Set.ofPred P).Infinite) (n0 T : ℕ) (hT : 0 < T)
    (hper : ∀ k, n0 ≤ k → (P (k + T) ↔ P k)) :
    ∃ d > 0, ∃ N : ℕ, ∀ j ≥ N,
      Nat.nth P (j + d + 1) - Nat.nth P (j + d) = Nat.nth P (j + 1) - Nat.nth P j := by
  have hc := gb_window_pos P hinf n0 T hT hper
  have hs := gb_nth_shift P hinf n0 T hper
  generalize Nat.count P (n0 + T) - Nat.count P n0 = c at hc hs
  refine ⟨c, hc, n0, fun j hj => ?_⟩
  rw [show j + c + 1 = j + 1 + c by omega, hs (j + 1) (by omega), hs j hj]
  omega

/-- Purely periodic predicate with period `T`: the enumeration shifts by `T` every `count P T` indices. -/
lemma gb_nth_shift_pure (hinf : (Set.ofPred P).Infinite) (T : ℕ) (hper : ∀ k, P (k + T) ↔ P k) :
    ∀ i, Nat.nth P (i + Nat.count P T) = Nat.nth P i + T := by
  intro i
  have h := gb_nth_shift P hinf 0 T (fun k _ => hper k) i (Nat.zero_le _)
  simpa using h

end GapBridge

lemma gb_mod (g : ℕ → ℕ) (L : ℕ) (h : ∀ j, g (j + L) = g j) (j : ℕ) : g j = g (j % L) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < L
    · rw [Nat.mod_eq_of_lt hj]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + L := ⟨j - L, by omega⟩
      by_cases hL : L = 0
      · subst hL; simp
      · rw [h, Nat.add_mod_right]
        exact ih m (by omega)

/-! ### The sequence modulo p: the state machine over `ZMod p` -/

abbrev KV (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

def kstep {p : ℕ} (v : KV p) : KV p :=
  (3 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 3 * v.2.1 + 3 * v.2.2.2,
    v.1 + 3 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 3 * v.2.2.2)

/-- Multiplication by `12 - 10 sqrt 2 - 8 sqrt 3 + 6 sqrt 6`, the product of the three conjugates. -/
def kadj {p : ℕ} (v : KV p) : KV p :=
  (12 * v.1 - 20 * v.2.1 - 24 * v.2.2.1 + 36 * v.2.2.2,
   -10 * v.1 + 12 * v.2.1 + 18 * v.2.2.1 - 24 * v.2.2.2,
   -8 * v.1 + 12 * v.2.1 + 12 * v.2.2.1 - 20 * v.2.2.2,
   6 * v.1 - 8 * v.2.1 - 10 * v.2.2.1 + 12 * v.2.2.2)

def kcast (p : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : KV p :=
  ((v.1 : ZMod p), (v.2.1 : ZMod p), (v.2.2.1 : ZMod p), (v.2.2.2 : ZMod p))

lemma kcoords_succ (n : ℕ) : coords (n + 1) =
    (3 * (coords n).1 + 2 * (coords n).2.1 + 3 * (coords n).2.2.1,
      (coords n).1 + 3 * (coords n).2.1 + 3 * (coords n).2.2.2,
      (coords n).1 + 3 * (coords n).2.2.1 + 2 * (coords n).2.2.2,
      (coords n).2.1 + (coords n).2.2.1 + 3 * (coords n).2.2.2) := by
  rw [coords]

lemma kcast_coords (p n : ℕ) : kcast p (coords n) = kstep^[n] ((1, 0, 0, 0) : KV p) := by
  induction n with
  | zero => simp [kcast, coords]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, kcoords_succ]
    simp only [kcast, kstep]
    push_cast
    rfl

lemma k_dvd_iff (p n : ℕ) : p ∣ a n ↔ (kstep^[n] ((1, 0, 0, 0) : KV p)).2.2.1 = 0 := by
  rw [← kcast_coords, ← ZMod.natCast_eq_zero_iff]
  rfl

lemma kstep_smul {p : ℕ} (c : ZMod p) (v : KV p) : kstep (c • v) = c • kstep v := by
  obtain ⟨x, y, z, t⟩ := v
  simp only [kstep, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma kiter_smul {p : ℕ} (c : ZMod p) (v : KV p) (n : ℕ) : kstep^[n] (c • v) = c • kstep^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, kstep_smul]

/-- If the state after `T` steps is a unit multiple of the initial state, divisibility has period `T`. -/
lemma k_per (p T : ℕ) (c c' : ZMod p) (hc : c' * c = 1)
    (hT : kstep^[T] ((1, 0, 0, 0) : KV p) = c • ((1, 0, 0, 0) : KV p)) (k : ℕ) :
    (p ∣ a (k + T) ↔ p ∣ a k) := by
  rw [k_dvd_iff, k_dvd_iff, Function.iterate_add_apply, hT, kiter_smul]
  generalize kstep^[k] ((1, 0, 0, 0) : KV p) = v
  obtain ⟨x, y, z, t⟩ := v
  simp only [Prod.smul_mk, smul_eq_mul]
  constructor
  · intro h
    calc z = (c' * c) * z := by rw [hc, one_mul]
      _ = c' * (c * z) := by ring
      _ = 0 := by rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

lemma kadj_step {p : ℕ} (v : KV p) :
    kadj (kstep v) = ((-8) * v.1, (-8) * v.2.1, (-8) * v.2.2.1, (-8) * v.2.2.2) := by
  obtain ⟨x, y, z, t⟩ := v
  simp only [kadj, kstep, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma k_eight_ne (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) : (-8 : ZMod p) ≠ 0 := by
  intro h0
  have h8 : ((8 : ℕ) : ZMod p) = 0 := by
    have := congrArg Neg.neg h0
    simpa using this
  rw [ZMod.natCast_eq_zero_iff] at h8
  have h8' : p ∣ 2 ^ 3 := by norm_num; exact h8
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h8'))

lemma kstep_inj (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    Function.Injective (kstep (p := p)) := by
  intro v v' h
  have h1 := kadj_step v
  have h2' := kadj_step v'
  rw [h] at h1
  rw [h1] at h2'
  have hne := k_eight_ne p h2
  obtain ⟨x, y, z, t⟩ := v
  obtain ⟨x', y', z', t'⟩ := v'
  simp only [Prod.mk.injEq] at h2'
  obtain ⟨e1, e2, e3, e4⟩ := h2'
  simp only [Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hne e1, mul_left_cancel₀ hne e2,
    mul_left_cancel₀ hne e3, mul_left_cancel₀ hne e4⟩

/-- For an odd prime the state sequence is purely periodic. -/
lemma k_periodic_odd (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    ∃ T : ℕ, 0 < T ∧ kstep^[T] ((1, 0, 0, 0) : KV p) = (1, 0, 0, 0) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => kstep^[n] ((1, 0, 0, 0) : KV p))
  have heq' : kstep^[i] ((1, 0, 0, 0) : KV p) = kstep^[j] ((1, 0, 0, 0) : KV p) := heq
  have key : ∀ i j : ℕ, i < j →
      kstep^[i] ((1, 0, 0, 0) : KV p) = kstep^[j] ((1, 0, 0, 0) : KV p) →
      ∃ T : ℕ, 0 < T ∧ kstep^[T] ((1, 0, 0, 0) : KV p) = (1, 0, 0, 0) := by
    intro i j hlt he
    refine ⟨j - i, by omega, ?_⟩
    apply (kstep_inj p h2).iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact he.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq'
  · exact key j i h heq'.symm

lemma k2_two : kstep^[2] ((1, 0, 0, 0) : KV 2) = 0 := by decide

lemma k2_zero : kstep (0 : KV 2) = 0 := by decide

lemma k2_all (n : ℕ) (hn : 2 ≤ n) : 2 ∣ a n := by
  rw [k_dvd_iff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Function.iterate_add_apply, k2_two]
  have hz : ∀ m : ℕ, kstep^[m] (0 : KV 2) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, k2_zero]
  rw [hz]
  rfl

lemma k_general (p : ℕ) (hp : p.Prime) : generalClaim p := by
  by_cases h2 : p = 2
  · subst h2
    have hper : ∀ k, 2 ≤ k → (2 ∣ a (k + 1) ↔ 2 ∣ a k) :=
      fun k hk => ⟨fun _ => k2_all k hk, fun _ => k2_all (k + 1) (by omega)⟩
    have hinf := gb_infinite (fun n => 2 ∣ a n) 2 1 2 (by norm_num) hper le_rfl (k2_all 2 le_rfl)
    exact ⟨hinf, gb_gaps_eventually (fun n => 2 ∣ a n) hinf 2 1 (by norm_num) hper⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨T, hT, hiter⟩ := k_periodic_odd p h2
    have hper : ∀ k, 0 ≤ k → (p ∣ a (k + T) ↔ p ∣ a k) :=
      fun k _ => k_per p T 1 1 (by simp) (by rw [one_smul]; exact hiter) k
    have h0 : p ∣ a 0 := dvd_zero p
    have hinf := gb_infinite (fun n => p ∣ a n) 0 T 0 hT hper le_rfl h0
    exact ⟨hinf, gb_gaps_eventually (fun n => p ∣ a n) hinf 0 T hT hper⟩

/-! ### The four displayed blocks (primes 3, 5, 11, 17) -/

lemma k3_iter : kstep^[6] ((1, 0, 0, 0) : KV 3) = (2 : ZMod 3) • ((1, 0, 0, 0) : KV 3) := by
  decide +kernel

lemma k3_per (k : ℕ) : (3 ∣ a (k + 6) ↔ 3 ∣ a k) :=
  k_per 3 6 2 2 (by decide) k3_iter k

lemma k3_inf : (Set.ofPred (fun n => 3 ∣ a n)).Infinite :=
  gb_infinite (fun n => 3 ∣ a n) 0 6 0 (by norm_num) (fun k _ => k3_per k) le_rfl (dvd_zero 3)

lemma k3_cnt : Nat.count (fun n => 3 ∣ a n) 6 = 4 := by decide +kernel

lemma k3_shift (i : ℕ) : Nat.nth (fun n => 3 ∣ a n) (i + 4) = Nat.nth (fun n => 3 ∣ a n) i + 6 := by
  have h := gb_nth_shift_pure (fun n => 3 ∣ a n) k3_inf 6 k3_per i
  rwa [k3_cnt] at h

lemma k3_n0 : Nat.nth (fun n => 3 ∣ a n) 0 = 0 := by
  have h := Nat.nth_count (p := (fun n => 3 ∣ a n)) (n := 0) (by decide +kernel)
  rwa [show Nat.count (fun n => 3 ∣ a n) 0 = 0 by decide +kernel] at h

lemma k3_n1 : Nat.nth (fun n => 3 ∣ a n) 1 = 2 := by
  have h := Nat.nth_count (p := (fun n => 3 ∣ a n)) (n := 2) (by decide +kernel)
  rwa [show Nat.count (fun n => 3 ∣ a n) 2 = 1 by decide +kernel] at h

lemma k3_n2 : Nat.nth (fun n => 3 ∣ a n) 2 = 3 := by
  have h := Nat.nth_count (p := (fun n => 3 ∣ a n)) (n := 3) (by decide +kernel)
  rwa [show Nat.count (fun n => 3 ∣ a n) 3 = 2 by decide +kernel] at h

lemma k3_n3 : Nat.nth (fun n => 3 ∣ a n) 3 = 4 := by
  have h := Nat.nth_count (p := (fun n => 3 ∣ a n)) (n := 4) (by decide +kernel)
  rwa [show Nat.count (fun n => 3 ∣ a n) 4 = 3 by decide +kernel] at h

lemma k3_n4 : Nat.nth (fun n => 3 ∣ a n) 4 = 6 := by
  have h := k3_shift 0
  have h0 := k3_n0
  have h1 : Nat.nth (fun n => 3 ∣ a n) 4 = Nat.nth (fun n => 3 ∣ a n) 0 + 6 := h
  omega

lemma k3_g0 : gap 3 0 = 2 := by
  have h1 := k3_n1
  have h0 := k3_n0
  show Nat.nth (fun n => 3 ∣ a n) 1 - Nat.nth (fun n => 3 ∣ a n) 0 = 2
  omega

lemma k3_g1 : gap 3 1 = 1 := by
  have h1 := k3_n2
  have h0 := k3_n1
  show Nat.nth (fun n => 3 ∣ a n) 2 - Nat.nth (fun n => 3 ∣ a n) 1 = 1
  omega

lemma k3_g2 : gap 3 2 = 1 := by
  have h1 := k3_n3
  have h0 := k3_n2
  show Nat.nth (fun n => 3 ∣ a n) 3 - Nat.nth (fun n => 3 ∣ a n) 2 = 1
  omega

lemma k3_g3 : gap 3 3 = 2 := by
  have h1 := k3_n4
  have h0 := k3_n3
  show Nat.nth (fun n => 3 ∣ a n) 4 - Nat.nth (fun n => 3 ∣ a n) 3 = 2
  omega

lemma k3_per_gap (j : ℕ) : gap 3 (j + 4) = gap 3 j := by
  have h1 := k3_shift (j + 1)
  have h0 := k3_shift j
  show Nat.nth (fun n => 3 ∣ a n) (j + 4 + 1) - Nat.nth (fun n => 3 ∣ a n) (j + 4) = Nat.nth (fun n => 3 ∣ a n) (j + 1) - Nat.nth (fun n => 3 ∣ a n) j
  rw [show j + 4 + 1 = j + 1 + 4 by omega, h1, h0]
  omega

lemma k3_tab (r : ℕ) (hr : r < 4) : gap 3 r = [2, 1, 1, 2].getD r 0 := by
  interval_cases r
  · exact k3_g0
  · exact k3_g1
  · exact k3_g2
  · exact k3_g3

lemma k3_all (j : ℕ) : gap 3 j = [2, 1, 1, 2].getD (j % 4) 0 := by
  rw [gb_mod (gap 3) 4 k3_per_gap j]
  exact k3_tab _ (Nat.mod_lt _ (by norm_num))

lemma k3_block : (∃ phase : ℕ, ∀ j, gap 3 j = [2, 1, 1, 2].getD ((j + phase) % [2, 1, 1, 2].length) 0) ∧
    purePeriod 3 [2, 1, 1, 2].length ∧ (∀ d, purePeriod 3 d → [2, 1, 1, 2].length ≤ d) := by
  refine ⟨⟨0, fun j => k3_all j⟩, ⟨by decide, fun j => k3_per_gap j⟩, ?_⟩
  intro d hd
  by_contra hlt
  have hlt' : d < 4 := not_le.mp hlt
  obtain ⟨hpos, hd⟩ := hd
  interval_cases d
  · have h := hd 0
    rw [k3_all, k3_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k3_all, k3_all] at h
    exact absurd h (by decide)
  · have h := hd 1
    rw [k3_all, k3_all] at h
    exact absurd h (by decide)

lemma k5_iter : kstep^[24] ((1, 0, 0, 0) : KV 5) = (1 : ZMod 5) • ((1, 0, 0, 0) : KV 5) := by
  decide +kernel

lemma k5_per (k : ℕ) : (5 ∣ a (k + 24) ↔ 5 ∣ a k) :=
  k_per 5 24 1 1 (by decide) k5_iter k

lemma k5_inf : (Set.ofPred (fun n => 5 ∣ a n)).Infinite :=
  gb_infinite (fun n => 5 ∣ a n) 0 24 0 (by norm_num) (fun k _ => k5_per k) le_rfl (dvd_zero 5)

lemma k5_cnt : Nat.count (fun n => 5 ∣ a n) 24 = 8 := by decide +kernel

lemma k5_shift (i : ℕ) : Nat.nth (fun n => 5 ∣ a n) (i + 8) = Nat.nth (fun n => 5 ∣ a n) i + 24 := by
  have h := gb_nth_shift_pure (fun n => 5 ∣ a n) k5_inf 24 k5_per i
  rwa [k5_cnt] at h

lemma k5_n0 : Nat.nth (fun n => 5 ∣ a n) 0 = 0 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 0) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 0 = 0 by decide +kernel] at h

lemma k5_n1 : Nat.nth (fun n => 5 ∣ a n) 1 = 6 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 6) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 6 = 1 by decide +kernel] at h

lemma k5_n2 : Nat.nth (fun n => 5 ∣ a n) 2 = 7 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 7) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 7 = 2 by decide +kernel] at h

lemma k5_n3 : Nat.nth (fun n => 5 ∣ a n) 3 = 8 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 8) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 8 = 3 by decide +kernel] at h

lemma k5_n4 : Nat.nth (fun n => 5 ∣ a n) 4 = 11 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 11) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 11 = 4 by decide +kernel] at h

lemma k5_n5 : Nat.nth (fun n => 5 ∣ a n) 5 = 12 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 12) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 12 = 5 by decide +kernel] at h

lemma k5_n6 : Nat.nth (fun n => 5 ∣ a n) 6 = 16 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 16) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 16 = 6 by decide +kernel] at h

lemma k5_n7 : Nat.nth (fun n => 5 ∣ a n) 7 = 18 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 18) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 18 = 7 by decide +kernel] at h

lemma k5_n8 : Nat.nth (fun n => 5 ∣ a n) 8 = 24 := by
  have h := k5_shift 0
  have h0 := k5_n0
  have h1 : Nat.nth (fun n => 5 ∣ a n) 8 = Nat.nth (fun n => 5 ∣ a n) 0 + 24 := h
  omega

lemma k5_g0 : gap 5 0 = 6 := by
  have h1 := k5_n1
  have h0 := k5_n0
  show Nat.nth (fun n => 5 ∣ a n) 1 - Nat.nth (fun n => 5 ∣ a n) 0 = 6
  omega

lemma k5_g1 : gap 5 1 = 1 := by
  have h1 := k5_n2
  have h0 := k5_n1
  show Nat.nth (fun n => 5 ∣ a n) 2 - Nat.nth (fun n => 5 ∣ a n) 1 = 1
  omega

lemma k5_g2 : gap 5 2 = 1 := by
  have h1 := k5_n3
  have h0 := k5_n2
  show Nat.nth (fun n => 5 ∣ a n) 3 - Nat.nth (fun n => 5 ∣ a n) 2 = 1
  omega

lemma k5_g3 : gap 5 3 = 3 := by
  have h1 := k5_n4
  have h0 := k5_n3
  show Nat.nth (fun n => 5 ∣ a n) 4 - Nat.nth (fun n => 5 ∣ a n) 3 = 3
  omega

lemma k5_g4 : gap 5 4 = 1 := by
  have h1 := k5_n5
  have h0 := k5_n4
  show Nat.nth (fun n => 5 ∣ a n) 5 - Nat.nth (fun n => 5 ∣ a n) 4 = 1
  omega

lemma k5_g5 : gap 5 5 = 4 := by
  have h1 := k5_n6
  have h0 := k5_n5
  show Nat.nth (fun n => 5 ∣ a n) 6 - Nat.nth (fun n => 5 ∣ a n) 5 = 4
  omega

lemma k5_g6 : gap 5 6 = 2 := by
  have h1 := k5_n7
  have h0 := k5_n6
  show Nat.nth (fun n => 5 ∣ a n) 7 - Nat.nth (fun n => 5 ∣ a n) 6 = 2
  omega

lemma k5_g7 : gap 5 7 = 6 := by
  have h1 := k5_n8
  have h0 := k5_n7
  show Nat.nth (fun n => 5 ∣ a n) 8 - Nat.nth (fun n => 5 ∣ a n) 7 = 6
  omega

lemma k5_per_gap (j : ℕ) : gap 5 (j + 8) = gap 5 j := by
  have h1 := k5_shift (j + 1)
  have h0 := k5_shift j
  show Nat.nth (fun n => 5 ∣ a n) (j + 8 + 1) - Nat.nth (fun n => 5 ∣ a n) (j + 8) = Nat.nth (fun n => 5 ∣ a n) (j + 1) - Nat.nth (fun n => 5 ∣ a n) j
  rw [show j + 8 + 1 = j + 1 + 8 by omega, h1, h0]
  omega

lemma k5_tab (r : ℕ) (hr : r < 8) : gap 5 r = [6, 1, 1, 3, 1, 4, 2, 6].getD r 0 := by
  interval_cases r
  · exact k5_g0
  · exact k5_g1
  · exact k5_g2
  · exact k5_g3
  · exact k5_g4
  · exact k5_g5
  · exact k5_g6
  · exact k5_g7

lemma k5_all (j : ℕ) : gap 5 j = [6, 1, 1, 3, 1, 4, 2, 6].getD (j % 8) 0 := by
  rw [gb_mod (gap 5) 8 k5_per_gap j]
  exact k5_tab _ (Nat.mod_lt _ (by norm_num))

lemma k5_block : (∃ phase : ℕ, ∀ j, gap 5 j = [6, 1, 1, 3, 1, 4, 2, 6].getD ((j + phase) % [6, 1, 1, 3, 1, 4, 2, 6].length) 0) ∧
    purePeriod 5 [6, 1, 1, 3, 1, 4, 2, 6].length ∧ (∀ d, purePeriod 5 d → [6, 1, 1, 3, 1, 4, 2, 6].length ≤ d) := by
  refine ⟨⟨0, fun j => k5_all j⟩, ⟨by decide, fun j => k5_per_gap j⟩, ?_⟩
  intro d hd
  by_contra hlt
  have hlt' : d < 8 := not_le.mp hlt
  obtain ⟨hpos, hd⟩ := hd
  interval_cases d
  · have h := hd 0
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)
  · have h := hd 1
    rw [k5_all, k5_all] at h
    exact absurd h (by decide)

lemma k11_iter : kstep^[60] ((1, 0, 0, 0) : KV 11) = (10 : ZMod 11) • ((1, 0, 0, 0) : KV 11) := by
  decide +kernel

lemma k11_per (k : ℕ) : (11 ∣ a (k + 60) ↔ 11 ∣ a k) :=
  k_per 11 60 10 10 (by decide) k11_iter k

lemma k11_inf : (Set.ofPred (fun n => 11 ∣ a n)).Infinite :=
  gb_infinite (fun n => 11 ∣ a n) 0 60 0 (by norm_num) (fun k _ => k11_per k) le_rfl (dvd_zero 11)

lemma k11_cnt : Nat.count (fun n => 11 ∣ a n) 60 = 10 := by decide +kernel

lemma k11_shift (i : ℕ) : Nat.nth (fun n => 11 ∣ a n) (i + 10) = Nat.nth (fun n => 11 ∣ a n) i + 60 := by
  have h := gb_nth_shift_pure (fun n => 11 ∣ a n) k11_inf 60 k11_per i
  rwa [k11_cnt] at h

lemma k11_n0 : Nat.nth (fun n => 11 ∣ a n) 0 = 0 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 0) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 0 = 0 by decide +kernel] at h

lemma k11_n1 : Nat.nth (fun n => 11 ∣ a n) 1 = 6 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 6) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 6 = 1 by decide +kernel] at h

lemma k11_n2 : Nat.nth (fun n => 11 ∣ a n) 2 = 8 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 8) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 8 = 2 by decide +kernel] at h

lemma k11_n3 : Nat.nth (fun n => 11 ∣ a n) 3 = 15 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 15) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 15 = 3 by decide +kernel] at h

lemma k11_n4 : Nat.nth (fun n => 11 ∣ a n) 4 = 18 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 18) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 18 = 4 by decide +kernel] at h

lemma k11_n5 : Nat.nth (fun n => 11 ∣ a n) 5 = 28 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 28) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 28 = 5 by decide +kernel] at h

lemma k11_n6 : Nat.nth (fun n => 11 ∣ a n) 6 = 30 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 30) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 30 = 6 by decide +kernel] at h

lemma k11_n7 : Nat.nth (fun n => 11 ∣ a n) 7 = 42 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 42) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 42 = 7 by decide +kernel] at h

lemma k11_n8 : Nat.nth (fun n => 11 ∣ a n) 8 = 45 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 45) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 45 = 8 by decide +kernel] at h

lemma k11_n9 : Nat.nth (fun n => 11 ∣ a n) 9 = 54 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 54) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 54 = 9 by decide +kernel] at h

lemma k11_n10 : Nat.nth (fun n => 11 ∣ a n) 10 = 60 := by
  have h := k11_shift 0
  have h0 := k11_n0
  have h1 : Nat.nth (fun n => 11 ∣ a n) 10 = Nat.nth (fun n => 11 ∣ a n) 0 + 60 := h
  omega

lemma k11_g0 : gap 11 0 = 6 := by
  have h1 := k11_n1
  have h0 := k11_n0
  show Nat.nth (fun n => 11 ∣ a n) 1 - Nat.nth (fun n => 11 ∣ a n) 0 = 6
  omega

lemma k11_g1 : gap 11 1 = 2 := by
  have h1 := k11_n2
  have h0 := k11_n1
  show Nat.nth (fun n => 11 ∣ a n) 2 - Nat.nth (fun n => 11 ∣ a n) 1 = 2
  omega

lemma k11_g2 : gap 11 2 = 7 := by
  have h1 := k11_n3
  have h0 := k11_n2
  show Nat.nth (fun n => 11 ∣ a n) 3 - Nat.nth (fun n => 11 ∣ a n) 2 = 7
  omega

lemma k11_g3 : gap 11 3 = 3 := by
  have h1 := k11_n4
  have h0 := k11_n3
  show Nat.nth (fun n => 11 ∣ a n) 4 - Nat.nth (fun n => 11 ∣ a n) 3 = 3
  omega

lemma k11_g4 : gap 11 4 = 10 := by
  have h1 := k11_n5
  have h0 := k11_n4
  show Nat.nth (fun n => 11 ∣ a n) 5 - Nat.nth (fun n => 11 ∣ a n) 4 = 10
  omega

lemma k11_g5 : gap 11 5 = 2 := by
  have h1 := k11_n6
  have h0 := k11_n5
  show Nat.nth (fun n => 11 ∣ a n) 6 - Nat.nth (fun n => 11 ∣ a n) 5 = 2
  omega

lemma k11_g6 : gap 11 6 = 12 := by
  have h1 := k11_n7
  have h0 := k11_n6
  show Nat.nth (fun n => 11 ∣ a n) 7 - Nat.nth (fun n => 11 ∣ a n) 6 = 12
  omega

lemma k11_g7 : gap 11 7 = 3 := by
  have h1 := k11_n8
  have h0 := k11_n7
  show Nat.nth (fun n => 11 ∣ a n) 8 - Nat.nth (fun n => 11 ∣ a n) 7 = 3
  omega

lemma k11_g8 : gap 11 8 = 9 := by
  have h1 := k11_n9
  have h0 := k11_n8
  show Nat.nth (fun n => 11 ∣ a n) 9 - Nat.nth (fun n => 11 ∣ a n) 8 = 9
  omega

lemma k11_g9 : gap 11 9 = 6 := by
  have h1 := k11_n10
  have h0 := k11_n9
  show Nat.nth (fun n => 11 ∣ a n) 10 - Nat.nth (fun n => 11 ∣ a n) 9 = 6
  omega

lemma k11_per_gap (j : ℕ) : gap 11 (j + 10) = gap 11 j := by
  have h1 := k11_shift (j + 1)
  have h0 := k11_shift j
  show Nat.nth (fun n => 11 ∣ a n) (j + 10 + 1) - Nat.nth (fun n => 11 ∣ a n) (j + 10) = Nat.nth (fun n => 11 ∣ a n) (j + 1) - Nat.nth (fun n => 11 ∣ a n) j
  rw [show j + 10 + 1 = j + 1 + 10 by omega, h1, h0]
  omega

lemma k11_tab (r : ℕ) (hr : r < 10) : gap 11 r = [6, 2, 7, 3, 10, 2, 12, 3, 9, 6].getD r 0 := by
  interval_cases r
  · exact k11_g0
  · exact k11_g1
  · exact k11_g2
  · exact k11_g3
  · exact k11_g4
  · exact k11_g5
  · exact k11_g6
  · exact k11_g7
  · exact k11_g8
  · exact k11_g9

lemma k11_all (j : ℕ) : gap 11 j = [6, 2, 7, 3, 10, 2, 12, 3, 9, 6].getD (j % 10) 0 := by
  rw [gb_mod (gap 11) 10 k11_per_gap j]
  exact k11_tab _ (Nat.mod_lt _ (by norm_num))

lemma k11_block : (∃ phase : ℕ, ∀ j, gap 11 j = [6, 2, 7, 3, 10, 2, 12, 3, 9, 6].getD ((j + phase) % [6, 2, 7, 3, 10, 2, 12, 3, 9, 6].length) 0) ∧
    purePeriod 11 [6, 2, 7, 3, 10, 2, 12, 3, 9, 6].length ∧ (∀ d, purePeriod 11 d → [6, 2, 7, 3, 10, 2, 12, 3, 9, 6].length ≤ d) := by
  refine ⟨⟨0, fun j => k11_all j⟩, ⟨by decide, fun j => k11_per_gap j⟩, ?_⟩
  intro d hd
  by_contra hlt
  have hlt' : d < 10 := not_le.mp hlt
  obtain ⟨hpos, hd⟩ := hd
  interval_cases d
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)
  · have h := hd 1
    rw [k11_all, k11_all] at h
    exact absurd h (by decide)

lemma k17_iter : kstep^[72] ((1, 0, 0, 0) : KV 17) = (4 : ZMod 17) • ((1, 0, 0, 0) : KV 17) := by
  decide +kernel

lemma k17_per (k : ℕ) : (17 ∣ a (k + 72) ↔ 17 ∣ a k) :=
  k_per 17 72 4 13 (by decide) k17_iter k

lemma k17_inf : (Set.ofPred (fun n => 17 ∣ a n)).Infinite :=
  gb_infinite (fun n => 17 ∣ a n) 0 72 0 (by norm_num) (fun k _ => k17_per k) le_rfl (dvd_zero 17)

lemma k17_cnt : Nat.count (fun n => 17 ∣ a n) 72 = 10 := by decide +kernel

lemma k17_shift (i : ℕ) : Nat.nth (fun n => 17 ∣ a n) (i + 10) = Nat.nth (fun n => 17 ∣ a n) i + 72 := by
  have h := gb_nth_shift_pure (fun n => 17 ∣ a n) k17_inf 72 k17_per i
  rwa [k17_cnt] at h

lemma k17_n0 : Nat.nth (fun n => 17 ∣ a n) 0 = 0 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 0) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 0 = 0 by decide +kernel] at h

lemma k17_n1 : Nat.nth (fun n => 17 ∣ a n) 1 = 14 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 14) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 14 = 1 by decide +kernel] at h

lemma k17_n2 : Nat.nth (fun n => 17 ∣ a n) 2 = 18 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 18) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 18 = 2 by decide +kernel] at h

lemma k17_n3 : Nat.nth (fun n => 17 ∣ a n) 3 = 22 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 22) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 22 = 3 by decide +kernel] at h

lemma k17_n4 : Nat.nth (fun n => 17 ∣ a n) 4 = 24 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 24) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 24 = 4 by decide +kernel] at h

lemma k17_n5 : Nat.nth (fun n => 17 ∣ a n) 5 = 36 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 36) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 36 = 5 by decide +kernel] at h

lemma k17_n6 : Nat.nth (fun n => 17 ∣ a n) 6 = 37 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 37) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 37 = 6 by decide +kernel] at h

lemma k17_n7 : Nat.nth (fun n => 17 ∣ a n) 7 = 48 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 48) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 48 = 7 by decide +kernel] at h

lemma k17_n8 : Nat.nth (fun n => 17 ∣ a n) 8 = 53 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 53) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 53 = 8 by decide +kernel] at h

lemma k17_n9 : Nat.nth (fun n => 17 ∣ a n) 9 = 54 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 54) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 54 = 9 by decide +kernel] at h

lemma k17_n10 : Nat.nth (fun n => 17 ∣ a n) 10 = 72 := by
  have h := k17_shift 0
  have h0 := k17_n0
  have h1 : Nat.nth (fun n => 17 ∣ a n) 10 = Nat.nth (fun n => 17 ∣ a n) 0 + 72 := h
  omega

lemma k17_g0 : gap 17 0 = 14 := by
  have h1 := k17_n1
  have h0 := k17_n0
  show Nat.nth (fun n => 17 ∣ a n) 1 - Nat.nth (fun n => 17 ∣ a n) 0 = 14
  omega

lemma k17_g1 : gap 17 1 = 4 := by
  have h1 := k17_n2
  have h0 := k17_n1
  show Nat.nth (fun n => 17 ∣ a n) 2 - Nat.nth (fun n => 17 ∣ a n) 1 = 4
  omega

lemma k17_g2 : gap 17 2 = 4 := by
  have h1 := k17_n3
  have h0 := k17_n2
  show Nat.nth (fun n => 17 ∣ a n) 3 - Nat.nth (fun n => 17 ∣ a n) 2 = 4
  omega

lemma k17_g3 : gap 17 3 = 2 := by
  have h1 := k17_n4
  have h0 := k17_n3
  show Nat.nth (fun n => 17 ∣ a n) 4 - Nat.nth (fun n => 17 ∣ a n) 3 = 2
  omega

lemma k17_g4 : gap 17 4 = 12 := by
  have h1 := k17_n5
  have h0 := k17_n4
  show Nat.nth (fun n => 17 ∣ a n) 5 - Nat.nth (fun n => 17 ∣ a n) 4 = 12
  omega

lemma k17_g5 : gap 17 5 = 1 := by
  have h1 := k17_n6
  have h0 := k17_n5
  show Nat.nth (fun n => 17 ∣ a n) 6 - Nat.nth (fun n => 17 ∣ a n) 5 = 1
  omega

lemma k17_g6 : gap 17 6 = 11 := by
  have h1 := k17_n7
  have h0 := k17_n6
  show Nat.nth (fun n => 17 ∣ a n) 7 - Nat.nth (fun n => 17 ∣ a n) 6 = 11
  omega

lemma k17_g7 : gap 17 7 = 5 := by
  have h1 := k17_n8
  have h0 := k17_n7
  show Nat.nth (fun n => 17 ∣ a n) 8 - Nat.nth (fun n => 17 ∣ a n) 7 = 5
  omega

lemma k17_g8 : gap 17 8 = 1 := by
  have h1 := k17_n9
  have h0 := k17_n8
  show Nat.nth (fun n => 17 ∣ a n) 9 - Nat.nth (fun n => 17 ∣ a n) 8 = 1
  omega

lemma k17_g9 : gap 17 9 = 18 := by
  have h1 := k17_n10
  have h0 := k17_n9
  show Nat.nth (fun n => 17 ∣ a n) 10 - Nat.nth (fun n => 17 ∣ a n) 9 = 18
  omega

lemma k17_per_gap (j : ℕ) : gap 17 (j + 10) = gap 17 j := by
  have h1 := k17_shift (j + 1)
  have h0 := k17_shift j
  show Nat.nth (fun n => 17 ∣ a n) (j + 10 + 1) - Nat.nth (fun n => 17 ∣ a n) (j + 10) = Nat.nth (fun n => 17 ∣ a n) (j + 1) - Nat.nth (fun n => 17 ∣ a n) j
  rw [show j + 10 + 1 = j + 1 + 10 by omega, h1, h0]
  omega

lemma k17_tab (r : ℕ) (hr : r < 10) : gap 17 r = [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].getD r 0 := by
  interval_cases r
  · exact k17_g0
  · exact k17_g1
  · exact k17_g2
  · exact k17_g3
  · exact k17_g4
  · exact k17_g5
  · exact k17_g6
  · exact k17_g7
  · exact k17_g8
  · exact k17_g9

lemma k17_all (j : ℕ) : gap 17 j = [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].getD (j % 10) 0 := by
  rw [gb_mod (gap 17) 10 k17_per_gap j]
  exact k17_tab _ (Nat.mod_lt _ (by norm_num))

lemma k17_block : (∃ phase : ℕ, ∀ j, gap 17 j = [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].getD ((j + phase) % [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].length) 0) ∧
    purePeriod 17 [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].length ∧ (∀ d, purePeriod 17 d → [14, 4, 4, 2, 12, 1, 11, 5, 1, 18].length ≤ d) := by
  refine ⟨⟨0, fun j => k17_all j⟩, ⟨by decide, fun j => k17_per_gap j⟩, ?_⟩
  intro d hd
  by_contra hlt
  have hlt' : d < 10 := not_le.mp hlt
  obtain ⟨hpos, hd⟩ := hd
  interval_cases d
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)
  · have h := hd 0
    rw [k17_all, k17_all] at h
    exact absurd h (by decide)

end A377115Corrected

open OMA.S_oeis_a377115 A377115Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a377115.main := by
  intro p hp
  refine ⟨k_general p hp, ?_⟩
  intro w hw
  simp only [displayed, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact k3_block
  · exact k5_block
  · exact k11_block
  · exact k17_block

