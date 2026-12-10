import OMAStatements.S_oeis_a377117

import Mathlib

/-!
# OEIS A377117: divisibility by every prime, eventually periodic gaps, and the six reported blocks (primes 3, 5, 11, 17, 31, 41)

The terms satisfy c(n+3) = 6 (c(n) + c(n+1)); modulo a prime other than 2, 3 the state is purely periodic.
A general lemma on `Nat.nth` of an eventually periodic predicate gives the gap statements; the blocks are checked
on one state period (T = 24, 40, 288, 30, 420 for 5, 11, 17, 31, 41).
-/

namespace A377117Corrected
open OMA.S_oeis_a377117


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
    ∀ i, n0 ≤ Nat.nth P i →
      Nat.nth P (i + (Nat.count P (n0 + T) - Nat.count P n0)) = Nat.nth P i + T := by
  intro i hge
  have hwin := gb_count_window P n0 T hper
  have hx := Nat.nth_mem_of_infinite hinf i
  have hcnt := Nat.count_nth_of_infinite hinf i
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
  have hj0 : n0 ≤ Nat.nth P j := le_trans hj ((Nat.nth_strictMono hinf).id_le j)
  have hj1 : n0 ≤ Nat.nth P (j + 1) :=
    le_trans (Nat.le_succ_of_le hj) ((Nat.nth_strictMono hinf).id_le (j + 1))
  rw [show j + c + 1 = j + 1 + c by omega, hs (j + 1) hj1, hs j hj0]
  omega

/-- A predicate that holds exactly from `n0` on is enumerated by `i + n0`. -/
lemma gb_nth_tail (n0 : ℕ) (h0 : ∀ n, P n ↔ n0 ≤ n) (i : ℕ) : Nat.nth P i = i + n0 := by
  have hz : ∀ m, m ≤ n0 → Nat.count P m = 0 := by
    intro m
    induction m with
    | zero => intro _; exact Nat.count_zero P
    | succ m ih =>
      intro hm
      have e := Nat.count_succ P m
      have hm' : ¬ P m := fun h => by have := (h0 m).mp h; omega
      rw [if_neg hm'] at e
      have := ih (by omega)
      omega
  have hc : ∀ j, Nat.count P (j + n0) = j := by
    intro j
    induction j with
    | zero => rw [Nat.zero_add]; exact hz n0 le_rfl
    | succ j ih =>
      have e := Nat.count_succ P (j + n0)
      rw [if_pos ((h0 _).mpr (by omega))] at e
      rw [show j + 1 + n0 = (j + n0) + 1 by omega]
      omega
  have h := Nat.nth_count (p := P) ((h0 (i + n0)).mpr (by omega))
  rwa [hc] at h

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

abbrev ZV (p : ℕ) := ZMod p × ZMod p × ZMod p

def zcast (p : ℕ) (u : ℕ × ℕ × ℕ) : ZV p := ((u.1 : ZMod p), (u.2.1 : ZMod p), (u.2.2 : ZMod p))

lemma zcast_advance (p : ℕ) (u : ℕ × ℕ × ℕ) : zcast p (advance u) = advance (zcast p u) := by
  simp only [zcast, advance]
  push_cast
  rfl

lemma zcast_state (p n : ℕ) : zcast p (state ℕ n) = advance^[n] ((0, 4, 6) : ZV p) := by
  induction n with
  | zero => simp [zcast, state]
  | succ n ih =>
    have e : state ℕ (n + 1) = advance (state ℕ n) := by
      unfold state
      rw [Function.iterate_succ_apply']
    rw [e, zcast_advance, ih, Function.iterate_succ_apply']

lemma z_dvd_iff (p m : ℕ) : p ∣ a (m + 2) ↔ (advance^[m + 1] ((0, 4, 6) : ZV p)).1 = 0 := by
  rw [← zcast_state, ← ZMod.natCast_eq_zero_iff]
  rfl

lemma zadv_smul {p : ℕ} (c : ZMod p) (u : ZV p) : advance (c • u) = c • advance u := by
  obtain ⟨x, y, z⟩ := u
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 6 * (c * x + c * y) = c * (6 * (x + y))
  ring

lemma ziter_smul {p : ℕ} (c : ZMod p) (u : ZV p) (n : ℕ) : advance^[n] (c • u) = c • advance^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, zadv_smul]

/-- If the state after `T` steps is a unit multiple of the initial state, divisibility has period `T` from 2 on. -/
lemma z_per (p T : ℕ) (c c' : ZMod p) (hc : c' * c = 1)
    (hT : advance^[T] ((0, 4, 6) : ZV p) = c • ((0, 4, 6) : ZV p)) (k : ℕ) (hk : 2 ≤ k) :
    (p ∣ a (k + T) ↔ p ∣ a k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 + T = (m + T) + 2 by omega, z_dvd_iff, z_dvd_iff,
    show m + T + 1 = (m + 1) + T by omega, Function.iterate_add_apply, hT, ziter_smul]
  generalize advance^[m + 1] ((0, 4, 6) : ZV p) = v
  obtain ⟨x, y, z⟩ := v
  show c * x = 0 ↔ x = 0
  constructor
  · intro h
    calc x = (c' * c) * x := by rw [hc, one_mul]
      _ = c' * (c * x) := by ring
      _ = 0 := by rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

lemma z_six_ne (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) : (6 : ZMod p) ≠ 0 := by
  intro h0
  have h6 : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h6
  have h6' : p ∣ 2 * 3 := h6
  rcases (Nat.Prime.dvd_mul hp.out).mp h6' with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)

lemma zadv_inj (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Function.Injective (advance : ZV p → ZV p) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [advance, Prod.mk.injEq] at h
  obtain ⟨h1, h2', h3'⟩ := h
  have h4 := mul_left_cancel₀ (z_six_ne p h2 h3) h3'
  rw [h1] at h4
  have hx : x = x' := add_right_cancel h4
  rw [hx, h1, h2']

/-- For a prime other than 2 and 3 the state sequence is purely periodic. -/
lemma z_periodic (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ∃ T : ℕ, 0 < T ∧ advance^[T] ((0, 4, 6) : ZV p) = (0, 4, 6) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => advance^[n] ((0, 4, 6) : ZV p))
  have heq' : advance^[i] ((0, 4, 6) : ZV p) = advance^[j] ((0, 4, 6) : ZV p) := heq
  have key : ∀ i j : ℕ, i < j →
      advance^[i] ((0, 4, 6) : ZV p) = advance^[j] ((0, 4, 6) : ZV p) →
      ∃ T : ℕ, 0 < T ∧ advance^[T] ((0, 4, 6) : ZV p) = (0, 4, 6) := by
    intro i j hlt he
    refine ⟨j - i, by omega, ?_⟩
    apply (zadv_inj p h2 h3).iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact he.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq'
  · exact key j i h heq'.symm

lemma z2_zero : ((0, 4, 6) : ZV 2) = 0 := by decide

lemma z2_adv : advance (0 : ZV 2) = 0 := by decide

lemma z2_iter (m : ℕ) : advance^[m] ((0, 4, 6) : ZV 2) = 0 := by
  induction m with
  | zero => exact z2_zero
  | succ m ih => rw [Function.iterate_succ_apply', ih, z2_adv]

lemma z2_ge (n : ℕ) (hn : 2 ≤ n) : 2 ∣ a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact (z_dvd_iff 2 m).mpr (congrArg Prod.fst (z2_iter (m + 1)))

lemma z3_two : advance^[2] ((0, 4, 6) : ZV 3) = 0 := by decide

lemma z3_adv : advance (0 : ZV 3) = 0 := by decide

lemma z3_iter (m : ℕ) : advance^[m + 2] ((0, 4, 6) : ZV 3) = 0 := by
  induction m with
  | zero => exact z3_two
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Function.iterate_succ_apply', ih, z3_adv]

lemma z3_ge (n : ℕ) (hn : 3 ≤ n) : 3 ∣ a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact (z_dvd_iff 3 (m + 1)).mpr (congrArg Prod.fst (z3_iter m))

lemma z_general : primeGaps := by
  intro p hp
  have key : ∀ (n0 T b : ℕ), 0 < T → (∀ k, n0 ≤ k → (p ∣ a (k + T) ↔ p ∣ a k)) → n0 ≤ b → p ∣ a b →
      ({n : ℕ | p ∣ a n}.Infinite ∧ ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K, gap p (i + L) = gap p i) := by
    intro n0 T b hT hper hb hPb
    have hinf := gb_infinite (fun n => p ∣ a n) n0 T b hT hper hb hPb
    obtain ⟨d, hd, N, h⟩ := gb_gaps_eventually (fun n => p ∣ a n) hinf n0 T hT hper
    exact ⟨hinf, N, d, hd, h⟩
  by_cases h2 : p = 2
  · subst h2
    exact key 2 1 2 (by norm_num)
      (fun k hk => ⟨fun _ => z2_ge k hk, fun _ => z2_ge (k + 1) (by omega)⟩) le_rfl (z2_ge 2 le_rfl)
  by_cases h3 : p = 3
  · subst h3
    exact key 3 1 3 (by norm_num)
      (fun k hk => ⟨fun _ => z3_ge k hk, fun _ => z3_ge (k + 1) (by omega)⟩) le_rfl (z3_ge 3 le_rfl)
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨T, hT, hiter⟩ := z_periodic p h2 h3
    have hper : ∀ k, 2 ≤ k → (p ∣ a (k + T) ↔ p ∣ a k) :=
      fun k hk => z_per p T 1 1 (by simp) (by rw [one_smul]; exact hiter) k hk
    have hb : p ∣ a (T + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
      exact (z_dvd_iff p m).mpr (congrArg Prod.fst hiter)
    exact key 2 T (T + 1) hT hper (by omega) hb

/-! ### The six reported blocks (primes 3, 5, 11, 17, 31, 41) -/

lemma z2_iff (n : ℕ) : 2 ∣ a n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : n < 2 := not_le.mp hlt
    interval_cases n
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact z2_ge n

/-- Not needed for the six-label correction: the first block `[1]` is also the gap sequence of the prime 2. -/
lemma z2_all (i : ℕ) : gap 2 i = [1].getD (i % 1) 0 := by
  have h1 := gb_nth_tail (fun n => 2 ∣ a n) 2 z2_iff (i + 1)
  have h0 := gb_nth_tail (fun n => 2 ∣ a n) 2 z2_iff i
  rw [Nat.mod_one]
  show Nat.nth (fun n => 2 ∣ a n) (i + 1) - Nat.nth (fun n => 2 ∣ a n) i = 1
  omega

lemma z3_iff (n : ℕ) : 3 ∣ a n ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : n < 3 := not_le.mp hlt
    interval_cases n
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact z3_ge n

lemma z3_all (i : ℕ) : gap 3 i = [1].getD (i % 1) 0 := by
  have h1 := gb_nth_tail (fun n => 3 ∣ a n) 3 z3_iff (i + 1)
  have h0 := gb_nth_tail (fun n => 3 ∣ a n) 3 z3_iff i
  rw [Nat.mod_one]
  show Nat.nth (fun n => 3 ∣ a n) (i + 1) - Nat.nth (fun n => 3 ∣ a n) i = 1
  omega

lemma z5_iter : advance^[24] ((0, 4, 6) : ZV 5) = (1 : ZMod 5) • ((0, 4, 6) : ZV 5) := by
  decide +kernel

lemma z5_per (k : ℕ) (hk : 2 ≤ k) : (5 ∣ a (k + 24) ↔ 5 ∣ a k) :=
  z_per 5 24 1 1 (by decide) z5_iter k hk

lemma z5_first : 5 ∣ a 5 := by decide +kernel

lemma z5_inf : (Set.ofPred (fun n => 5 ∣ a n)).Infinite :=
  gb_infinite (fun n => 5 ∣ a n) 2 24 5 (by norm_num) z5_per (by norm_num) z5_first

lemma z5_cnt : Nat.count (fun n => 5 ∣ a n) (2 + 24) - Nat.count (fun n => 5 ∣ a n) 2 = 5 := by decide +kernel

lemma z5_n0 : Nat.nth (fun n => 5 ∣ a n) 0 = 5 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 5) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 5 = 0 by decide +kernel] at h

lemma z5_n1 : Nat.nth (fun n => 5 ∣ a n) 1 = 6 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 6) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 6 = 1 by decide +kernel] at h

lemma z5_n2 : Nat.nth (fun n => 5 ∣ a n) 2 = 8 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 8) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 8 = 2 by decide +kernel] at h

lemma z5_n3 : Nat.nth (fun n => 5 ∣ a n) 3 = 16 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 16) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 16 = 3 by decide +kernel] at h

lemma z5_n4 : Nat.nth (fun n => 5 ∣ a n) 4 = 25 := by
  have h := Nat.nth_count (p := (fun n => 5 ∣ a n)) (n := 25) (by decide +kernel)
  rwa [show Nat.count (fun n => 5 ∣ a n) 25 = 4 by decide +kernel] at h

lemma z5_shift (i : ℕ) : Nat.nth (fun n => 5 ∣ a n) (i + 5) = Nat.nth (fun n => 5 ∣ a n) i + 24 := by
  have hge : 2 ≤ Nat.nth (fun n => 5 ∣ a n) i := by
    have hm := Nat.nth_monotone z5_inf (Nat.zero_le i)
    have h0 := z5_n0
    omega
  have h := gb_nth_shift (fun n => 5 ∣ a n) z5_inf 2 24 z5_per i hge
  rwa [z5_cnt] at h

lemma z5_n5 : Nat.nth (fun n => 5 ∣ a n) 5 = 29 := by
  have h := z5_shift 0
  have h0 := z5_n0
  have h1 : Nat.nth (fun n => 5 ∣ a n) 5 = Nat.nth (fun n => 5 ∣ a n) 0 + 24 := h
  omega

lemma z5_g0 : gap 5 0 = 1 := by
  have h1 := z5_n1
  have h0 := z5_n0
  show Nat.nth (fun n => 5 ∣ a n) 1 - Nat.nth (fun n => 5 ∣ a n) 0 = 1
  omega

lemma z5_g1 : gap 5 1 = 2 := by
  have h1 := z5_n2
  have h0 := z5_n1
  show Nat.nth (fun n => 5 ∣ a n) 2 - Nat.nth (fun n => 5 ∣ a n) 1 = 2
  omega

lemma z5_g2 : gap 5 2 = 8 := by
  have h1 := z5_n3
  have h0 := z5_n2
  show Nat.nth (fun n => 5 ∣ a n) 3 - Nat.nth (fun n => 5 ∣ a n) 2 = 8
  omega

lemma z5_g3 : gap 5 3 = 9 := by
  have h1 := z5_n4
  have h0 := z5_n3
  show Nat.nth (fun n => 5 ∣ a n) 4 - Nat.nth (fun n => 5 ∣ a n) 3 = 9
  omega

lemma z5_g4 : gap 5 4 = 4 := by
  have h1 := z5_n5
  have h0 := z5_n4
  show Nat.nth (fun n => 5 ∣ a n) 5 - Nat.nth (fun n => 5 ∣ a n) 4 = 4
  omega

lemma z5_per_gap (j : ℕ) : gap 5 (j + 5) = gap 5 j := by
  have h1 := z5_shift (j + 1)
  have h0 := z5_shift j
  show Nat.nth (fun n => 5 ∣ a n) (j + 5 + 1) - Nat.nth (fun n => 5 ∣ a n) (j + 5) = Nat.nth (fun n => 5 ∣ a n) (j + 1) - Nat.nth (fun n => 5 ∣ a n) j
  rw [show j + 5 + 1 = j + 1 + 5 by omega, h1, h0]
  omega

lemma z5_tab (r : ℕ) (hr : r < 5) : gap 5 r = [1, 2, 8, 9, 4].getD r 0 := by
  interval_cases r
  · exact z5_g0
  · exact z5_g1
  · exact z5_g2
  · exact z5_g3
  · exact z5_g4

lemma z5_all (j : ℕ) : gap 5 j = [1, 2, 8, 9, 4].getD (j % 5) 0 := by
  rw [gb_mod (gap 5) 5 z5_per_gap j]
  exact z5_tab _ (Nat.mod_lt _ (by norm_num))

lemma z11_iter : advance^[40] ((0, 4, 6) : ZV 11) = (1 : ZMod 11) • ((0, 4, 6) : ZV 11) := by
  decide +kernel

lemma z11_per (k : ℕ) (hk : 2 ≤ k) : (11 ∣ a (k + 40) ↔ 11 ∣ a k) :=
  z_per 11 40 1 1 (by decide) z11_iter k hk

lemma z11_first : 11 ∣ a 11 := by decide +kernel

lemma z11_inf : (Set.ofPred (fun n => 11 ∣ a n)).Infinite :=
  gb_infinite (fun n => 11 ∣ a n) 2 40 11 (by norm_num) z11_per (by norm_num) z11_first

lemma z11_cnt : Nat.count (fun n => 11 ∣ a n) (2 + 40) - Nat.count (fun n => 11 ∣ a n) 2 = 3 := by decide +kernel

lemma z11_n0 : Nat.nth (fun n => 11 ∣ a n) 0 = 11 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 11) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 11 = 0 by decide +kernel] at h

lemma z11_n1 : Nat.nth (fun n => 11 ∣ a n) 1 = 32 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 32) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 32 = 1 by decide +kernel] at h

lemma z11_n2 : Nat.nth (fun n => 11 ∣ a n) 2 = 41 := by
  have h := Nat.nth_count (p := (fun n => 11 ∣ a n)) (n := 41) (by decide +kernel)
  rwa [show Nat.count (fun n => 11 ∣ a n) 41 = 2 by decide +kernel] at h

lemma z11_shift (i : ℕ) : Nat.nth (fun n => 11 ∣ a n) (i + 3) = Nat.nth (fun n => 11 ∣ a n) i + 40 := by
  have hge : 2 ≤ Nat.nth (fun n => 11 ∣ a n) i := by
    have hm := Nat.nth_monotone z11_inf (Nat.zero_le i)
    have h0 := z11_n0
    omega
  have h := gb_nth_shift (fun n => 11 ∣ a n) z11_inf 2 40 z11_per i hge
  rwa [z11_cnt] at h

lemma z11_n3 : Nat.nth (fun n => 11 ∣ a n) 3 = 51 := by
  have h := z11_shift 0
  have h0 := z11_n0
  have h1 : Nat.nth (fun n => 11 ∣ a n) 3 = Nat.nth (fun n => 11 ∣ a n) 0 + 40 := h
  omega

lemma z11_g0 : gap 11 0 = 21 := by
  have h1 := z11_n1
  have h0 := z11_n0
  show Nat.nth (fun n => 11 ∣ a n) 1 - Nat.nth (fun n => 11 ∣ a n) 0 = 21
  omega

lemma z11_g1 : gap 11 1 = 9 := by
  have h1 := z11_n2
  have h0 := z11_n1
  show Nat.nth (fun n => 11 ∣ a n) 2 - Nat.nth (fun n => 11 ∣ a n) 1 = 9
  omega

lemma z11_g2 : gap 11 2 = 10 := by
  have h1 := z11_n3
  have h0 := z11_n2
  show Nat.nth (fun n => 11 ∣ a n) 3 - Nat.nth (fun n => 11 ∣ a n) 2 = 10
  omega

lemma z11_per_gap (j : ℕ) : gap 11 (j + 3) = gap 11 j := by
  have h1 := z11_shift (j + 1)
  have h0 := z11_shift j
  show Nat.nth (fun n => 11 ∣ a n) (j + 3 + 1) - Nat.nth (fun n => 11 ∣ a n) (j + 3) = Nat.nth (fun n => 11 ∣ a n) (j + 1) - Nat.nth (fun n => 11 ∣ a n) j
  rw [show j + 3 + 1 = j + 1 + 3 by omega, h1, h0]
  omega

lemma z11_tab (r : ℕ) (hr : r < 3) : gap 11 r = [21, 9, 10].getD r 0 := by
  interval_cases r
  · exact z11_g0
  · exact z11_g1
  · exact z11_g2

lemma z11_all (j : ℕ) : gap 11 j = [21, 9, 10].getD (j % 3) 0 := by
  rw [gb_mod (gap 11) 3 z11_per_gap j]
  exact z11_tab _ (Nat.mod_lt _ (by norm_num))

lemma z17_iter : advance^[288] ((0, 4, 6) : ZV 17) = (1 : ZMod 17) • ((0, 4, 6) : ZV 17) := by
  decide +kernel

lemma z17_per (k : ℕ) (hk : 2 ≤ k) : (17 ∣ a (k + 288) ↔ 17 ∣ a k) :=
  z_per 17 288 1 1 (by decide) z17_iter k hk

lemma z17_first : 17 ∣ a 17 := by decide +kernel

lemma z17_inf : (Set.ofPred (fun n => 17 ∣ a n)).Infinite :=
  gb_infinite (fun n => 17 ∣ a n) 2 288 17 (by norm_num) z17_per (by norm_num) z17_first

lemma z17_cnt : Nat.count (fun n => 17 ∣ a n) (2 + 288) - Nat.count (fun n => 17 ∣ a n) 2 = 17 := by decide +kernel

lemma z17_n0 : Nat.nth (fun n => 17 ∣ a n) 0 = 17 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 17) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 17 = 0 by decide +kernel] at h

lemma z17_n1 : Nat.nth (fun n => 17 ∣ a n) 1 = 25 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 25) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 25 = 1 by decide +kernel] at h

lemma z17_n2 : Nat.nth (fun n => 17 ∣ a n) 2 = 67 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 67) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 67 = 2 by decide +kernel] at h

lemma z17_n3 : Nat.nth (fun n => 17 ∣ a n) 3 = 74 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 74) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 74 = 3 by decide +kernel] at h

lemma z17_n4 : Nat.nth (fun n => 17 ∣ a n) 4 = 93 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 93) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 93 = 4 by decide +kernel] at h

lemma z17_n5 : Nat.nth (fun n => 17 ∣ a n) 5 = 94 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 94) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 94 = 5 by decide +kernel] at h

lemma z17_n6 : Nat.nth (fun n => 17 ∣ a n) 6 = 96 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 96) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 96 = 6 by decide +kernel] at h

lemma z17_n7 : Nat.nth (fun n => 17 ∣ a n) 7 = 106 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 106) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 106 = 7 by decide +kernel] at h

lemma z17_n8 : Nat.nth (fun n => 17 ∣ a n) 8 = 137 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 137) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 137 = 8 by decide +kernel] at h

lemma z17_n9 : Nat.nth (fun n => 17 ∣ a n) 9 = 141 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 141) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 141 = 9 by decide +kernel] at h

lemma z17_n10 : Nat.nth (fun n => 17 ∣ a n) 10 = 152 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 152) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 152 = 10 by decide +kernel] at h

lemma z17_n11 : Nat.nth (fun n => 17 ∣ a n) 11 = 158 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 158) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 158 = 11 by decide +kernel] at h

lemma z17_n12 : Nat.nth (fun n => 17 ∣ a n) 12 = 192 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 192) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 192 = 12 by decide +kernel] at h

lemma z17_n13 : Nat.nth (fun n => 17 ∣ a n) 13 = 252 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 252) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 252 = 13 by decide +kernel] at h

lemma z17_n14 : Nat.nth (fun n => 17 ∣ a n) 14 = 275 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 275) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 275 = 14 by decide +kernel] at h

lemma z17_n15 : Nat.nth (fun n => 17 ∣ a n) 15 = 280 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 280) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 280 = 15 by decide +kernel] at h

lemma z17_n16 : Nat.nth (fun n => 17 ∣ a n) 16 = 289 := by
  have h := Nat.nth_count (p := (fun n => 17 ∣ a n)) (n := 289) (by decide +kernel)
  rwa [show Nat.count (fun n => 17 ∣ a n) 289 = 16 by decide +kernel] at h

lemma z17_shift (i : ℕ) : Nat.nth (fun n => 17 ∣ a n) (i + 17) = Nat.nth (fun n => 17 ∣ a n) i + 288 := by
  have hge : 2 ≤ Nat.nth (fun n => 17 ∣ a n) i := by
    have hm := Nat.nth_monotone z17_inf (Nat.zero_le i)
    have h0 := z17_n0
    omega
  have h := gb_nth_shift (fun n => 17 ∣ a n) z17_inf 2 288 z17_per i hge
  rwa [z17_cnt] at h

lemma z17_n17 : Nat.nth (fun n => 17 ∣ a n) 17 = 305 := by
  have h := z17_shift 0
  have h0 := z17_n0
  have h1 : Nat.nth (fun n => 17 ∣ a n) 17 = Nat.nth (fun n => 17 ∣ a n) 0 + 288 := h
  omega

lemma z17_g0 : gap 17 0 = 8 := by
  have h1 := z17_n1
  have h0 := z17_n0
  show Nat.nth (fun n => 17 ∣ a n) 1 - Nat.nth (fun n => 17 ∣ a n) 0 = 8
  omega

lemma z17_g1 : gap 17 1 = 42 := by
  have h1 := z17_n2
  have h0 := z17_n1
  show Nat.nth (fun n => 17 ∣ a n) 2 - Nat.nth (fun n => 17 ∣ a n) 1 = 42
  omega

lemma z17_g2 : gap 17 2 = 7 := by
  have h1 := z17_n3
  have h0 := z17_n2
  show Nat.nth (fun n => 17 ∣ a n) 3 - Nat.nth (fun n => 17 ∣ a n) 2 = 7
  omega

lemma z17_g3 : gap 17 3 = 19 := by
  have h1 := z17_n4
  have h0 := z17_n3
  show Nat.nth (fun n => 17 ∣ a n) 4 - Nat.nth (fun n => 17 ∣ a n) 3 = 19
  omega

lemma z17_g4 : gap 17 4 = 1 := by
  have h1 := z17_n5
  have h0 := z17_n4
  show Nat.nth (fun n => 17 ∣ a n) 5 - Nat.nth (fun n => 17 ∣ a n) 4 = 1
  omega

lemma z17_g5 : gap 17 5 = 2 := by
  have h1 := z17_n6
  have h0 := z17_n5
  show Nat.nth (fun n => 17 ∣ a n) 6 - Nat.nth (fun n => 17 ∣ a n) 5 = 2
  omega

lemma z17_g6 : gap 17 6 = 10 := by
  have h1 := z17_n7
  have h0 := z17_n6
  show Nat.nth (fun n => 17 ∣ a n) 7 - Nat.nth (fun n => 17 ∣ a n) 6 = 10
  omega

lemma z17_g7 : gap 17 7 = 31 := by
  have h1 := z17_n8
  have h0 := z17_n7
  show Nat.nth (fun n => 17 ∣ a n) 8 - Nat.nth (fun n => 17 ∣ a n) 7 = 31
  omega

lemma z17_g8 : gap 17 8 = 4 := by
  have h1 := z17_n9
  have h0 := z17_n8
  show Nat.nth (fun n => 17 ∣ a n) 9 - Nat.nth (fun n => 17 ∣ a n) 8 = 4
  omega

lemma z17_g9 : gap 17 9 = 11 := by
  have h1 := z17_n10
  have h0 := z17_n9
  show Nat.nth (fun n => 17 ∣ a n) 10 - Nat.nth (fun n => 17 ∣ a n) 9 = 11
  omega

lemma z17_g10 : gap 17 10 = 6 := by
  have h1 := z17_n11
  have h0 := z17_n10
  show Nat.nth (fun n => 17 ∣ a n) 11 - Nat.nth (fun n => 17 ∣ a n) 10 = 6
  omega

lemma z17_g11 : gap 17 11 = 34 := by
  have h1 := z17_n12
  have h0 := z17_n11
  show Nat.nth (fun n => 17 ∣ a n) 12 - Nat.nth (fun n => 17 ∣ a n) 11 = 34
  omega

lemma z17_g12 : gap 17 12 = 60 := by
  have h1 := z17_n13
  have h0 := z17_n12
  show Nat.nth (fun n => 17 ∣ a n) 13 - Nat.nth (fun n => 17 ∣ a n) 12 = 60
  omega

lemma z17_g13 : gap 17 13 = 23 := by
  have h1 := z17_n14
  have h0 := z17_n13
  show Nat.nth (fun n => 17 ∣ a n) 14 - Nat.nth (fun n => 17 ∣ a n) 13 = 23
  omega

lemma z17_g14 : gap 17 14 = 5 := by
  have h1 := z17_n15
  have h0 := z17_n14
  show Nat.nth (fun n => 17 ∣ a n) 15 - Nat.nth (fun n => 17 ∣ a n) 14 = 5
  omega

lemma z17_g15 : gap 17 15 = 9 := by
  have h1 := z17_n16
  have h0 := z17_n15
  show Nat.nth (fun n => 17 ∣ a n) 16 - Nat.nth (fun n => 17 ∣ a n) 15 = 9
  omega

lemma z17_g16 : gap 17 16 = 16 := by
  have h1 := z17_n17
  have h0 := z17_n16
  show Nat.nth (fun n => 17 ∣ a n) 17 - Nat.nth (fun n => 17 ∣ a n) 16 = 16
  omega

lemma z17_per_gap (j : ℕ) : gap 17 (j + 17) = gap 17 j := by
  have h1 := z17_shift (j + 1)
  have h0 := z17_shift j
  show Nat.nth (fun n => 17 ∣ a n) (j + 17 + 1) - Nat.nth (fun n => 17 ∣ a n) (j + 17) = Nat.nth (fun n => 17 ∣ a n) (j + 1) - Nat.nth (fun n => 17 ∣ a n) j
  rw [show j + 17 + 1 = j + 1 + 17 by omega, h1, h0]
  omega

lemma z17_tab (r : ℕ) (hr : r < 17) : gap 17 r = [8, 42, 7, 19, 1, 2, 10, 31, 4, 11, 6, 34, 60, 23, 5, 9, 16].getD r 0 := by
  interval_cases r
  · exact z17_g0
  · exact z17_g1
  · exact z17_g2
  · exact z17_g3
  · exact z17_g4
  · exact z17_g5
  · exact z17_g6
  · exact z17_g7
  · exact z17_g8
  · exact z17_g9
  · exact z17_g10
  · exact z17_g11
  · exact z17_g12
  · exact z17_g13
  · exact z17_g14
  · exact z17_g15
  · exact z17_g16

lemma z17_all (j : ℕ) : gap 17 j = [8, 42, 7, 19, 1, 2, 10, 31, 4, 11, 6, 34, 60, 23, 5, 9, 16].getD (j % 17) 0 := by
  rw [gb_mod (gap 17) 17 z17_per_gap j]
  exact z17_tab _ (Nat.mod_lt _ (by norm_num))

lemma z31_iter : advance^[30] ((0, 4, 6) : ZV 31) = (1 : ZMod 31) • ((0, 4, 6) : ZV 31) := by
  decide +kernel

lemma z31_per (k : ℕ) (hk : 2 ≤ k) : (31 ∣ a (k + 30) ↔ 31 ∣ a k) :=
  z_per 31 30 1 1 (by decide) z31_iter k hk

lemma z31_first : 31 ∣ a 22 := by decide +kernel

lemma z31_inf : (Set.ofPred (fun n => 31 ∣ a n)).Infinite :=
  gb_infinite (fun n => 31 ∣ a n) 2 30 22 (by norm_num) z31_per (by norm_num) z31_first

lemma z31_cnt : Nat.count (fun n => 31 ∣ a n) (2 + 30) - Nat.count (fun n => 31 ∣ a n) 2 = 2 := by decide +kernel

lemma z31_n0 : Nat.nth (fun n => 31 ∣ a n) 0 = 22 := by
  have h := Nat.nth_count (p := (fun n => 31 ∣ a n)) (n := 22) (by decide +kernel)
  rwa [show Nat.count (fun n => 31 ∣ a n) 22 = 0 by decide +kernel] at h

lemma z31_n1 : Nat.nth (fun n => 31 ∣ a n) 1 = 31 := by
  have h := Nat.nth_count (p := (fun n => 31 ∣ a n)) (n := 31) (by decide +kernel)
  rwa [show Nat.count (fun n => 31 ∣ a n) 31 = 1 by decide +kernel] at h

lemma z31_shift (i : ℕ) : Nat.nth (fun n => 31 ∣ a n) (i + 2) = Nat.nth (fun n => 31 ∣ a n) i + 30 := by
  have hge : 2 ≤ Nat.nth (fun n => 31 ∣ a n) i := by
    have hm := Nat.nth_monotone z31_inf (Nat.zero_le i)
    have h0 := z31_n0
    omega
  have h := gb_nth_shift (fun n => 31 ∣ a n) z31_inf 2 30 z31_per i hge
  rwa [z31_cnt] at h

lemma z31_n2 : Nat.nth (fun n => 31 ∣ a n) 2 = 52 := by
  have h := z31_shift 0
  have h0 := z31_n0
  have h1 : Nat.nth (fun n => 31 ∣ a n) 2 = Nat.nth (fun n => 31 ∣ a n) 0 + 30 := h
  omega

lemma z31_g0 : gap 31 0 = 9 := by
  have h1 := z31_n1
  have h0 := z31_n0
  show Nat.nth (fun n => 31 ∣ a n) 1 - Nat.nth (fun n => 31 ∣ a n) 0 = 9
  omega

lemma z31_g1 : gap 31 1 = 21 := by
  have h1 := z31_n2
  have h0 := z31_n1
  show Nat.nth (fun n => 31 ∣ a n) 2 - Nat.nth (fun n => 31 ∣ a n) 1 = 21
  omega

lemma z31_per_gap (j : ℕ) : gap 31 (j + 2) = gap 31 j := by
  have h1 := z31_shift (j + 1)
  have h0 := z31_shift j
  show Nat.nth (fun n => 31 ∣ a n) (j + 2 + 1) - Nat.nth (fun n => 31 ∣ a n) (j + 2) = Nat.nth (fun n => 31 ∣ a n) (j + 1) - Nat.nth (fun n => 31 ∣ a n) j
  rw [show j + 2 + 1 = j + 1 + 2 by omega, h1, h0]
  omega

lemma z31_tab (r : ℕ) (hr : r < 2) : gap 31 r = [9, 21].getD r 0 := by
  interval_cases r
  · exact z31_g0
  · exact z31_g1

lemma z31_all (j : ℕ) : gap 31 j = [9, 21].getD (j % 2) 0 := by
  rw [gb_mod (gap 31) 2 z31_per_gap j]
  exact z31_tab _ (Nat.mod_lt _ (by norm_num))

lemma z41_iter : advance^[420] ((0, 4, 6) : ZV 41) = (40 : ZMod 41) • ((0, 4, 6) : ZV 41) := by
  decide +kernel

lemma z41_per (k : ℕ) (hk : 2 ≤ k) : (41 ∣ a (k + 420) ↔ 41 ∣ a k) :=
  z_per 41 420 40 40 (by decide) z41_iter k hk

lemma z41_first : 41 ∣ a 26 := by decide +kernel

lemma z41_inf : (Set.ofPred (fun n => 41 ∣ a n)).Infinite :=
  gb_infinite (fun n => 41 ∣ a n) 2 420 26 (by norm_num) z41_per (by norm_num) z41_first

lemma z41_cnt : Nat.count (fun n => 41 ∣ a n) (2 + 420) - Nat.count (fun n => 41 ∣ a n) 2 = 13 := by decide +kernel

lemma z41_n0 : Nat.nth (fun n => 41 ∣ a n) 0 = 26 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 26) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 26 = 0 by decide +kernel] at h

lemma z41_n1 : Nat.nth (fun n => 41 ∣ a n) 1 = 41 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 41) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 41 = 1 by decide +kernel] at h

lemma z41_n2 : Nat.nth (fun n => 41 ∣ a n) 2 = 92 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 92) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 92 = 2 by decide +kernel] at h

lemma z41_n3 : Nat.nth (fun n => 41 ∣ a n) 3 = 137 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 137) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 137 = 3 by decide +kernel] at h

lemma z41_n4 : Nat.nth (fun n => 41 ∣ a n) 4 = 138 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 138) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 138 = 4 by decide +kernel] at h

lemma z41_n5 : Nat.nth (fun n => 41 ∣ a n) 5 = 140 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 140) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 140 = 5 by decide +kernel] at h

lemma z41_n6 : Nat.nth (fun n => 41 ∣ a n) 6 = 157 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 157) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 157 = 6 by decide +kernel] at h

lemma z41_n7 : Nat.nth (fun n => 41 ∣ a n) 7 = 198 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 198) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 198 = 7 by decide +kernel] at h

lemma z41_n8 : Nat.nth (fun n => 41 ∣ a n) 8 = 226 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 226) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 226 = 8 by decide +kernel] at h

lemma z41_n9 : Nat.nth (fun n => 41 ∣ a n) 9 = 280 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 280) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 280 = 9 by decide +kernel] at h

lemma z41_n10 : Nat.nth (fun n => 41 ∣ a n) 10 = 399 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 399) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 399 = 10 by decide +kernel] at h

lemma z41_n11 : Nat.nth (fun n => 41 ∣ a n) 11 = 412 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 412) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 412 = 11 by decide +kernel] at h

lemma z41_n12 : Nat.nth (fun n => 41 ∣ a n) 12 = 421 := by
  have h := Nat.nth_count (p := (fun n => 41 ∣ a n)) (n := 421) (by decide +kernel)
  rwa [show Nat.count (fun n => 41 ∣ a n) 421 = 12 by decide +kernel] at h

lemma z41_shift (i : ℕ) : Nat.nth (fun n => 41 ∣ a n) (i + 13) = Nat.nth (fun n => 41 ∣ a n) i + 420 := by
  have hge : 2 ≤ Nat.nth (fun n => 41 ∣ a n) i := by
    have hm := Nat.nth_monotone z41_inf (Nat.zero_le i)
    have h0 := z41_n0
    omega
  have h := gb_nth_shift (fun n => 41 ∣ a n) z41_inf 2 420 z41_per i hge
  rwa [z41_cnt] at h

lemma z41_n13 : Nat.nth (fun n => 41 ∣ a n) 13 = 446 := by
  have h := z41_shift 0
  have h0 := z41_n0
  have h1 : Nat.nth (fun n => 41 ∣ a n) 13 = Nat.nth (fun n => 41 ∣ a n) 0 + 420 := h
  omega

lemma z41_g0 : gap 41 0 = 15 := by
  have h1 := z41_n1
  have h0 := z41_n0
  show Nat.nth (fun n => 41 ∣ a n) 1 - Nat.nth (fun n => 41 ∣ a n) 0 = 15
  omega

lemma z41_g1 : gap 41 1 = 51 := by
  have h1 := z41_n2
  have h0 := z41_n1
  show Nat.nth (fun n => 41 ∣ a n) 2 - Nat.nth (fun n => 41 ∣ a n) 1 = 51
  omega

lemma z41_g2 : gap 41 2 = 45 := by
  have h1 := z41_n3
  have h0 := z41_n2
  show Nat.nth (fun n => 41 ∣ a n) 3 - Nat.nth (fun n => 41 ∣ a n) 2 = 45
  omega

lemma z41_g3 : gap 41 3 = 1 := by
  have h1 := z41_n4
  have h0 := z41_n3
  show Nat.nth (fun n => 41 ∣ a n) 4 - Nat.nth (fun n => 41 ∣ a n) 3 = 1
  omega

lemma z41_g4 : gap 41 4 = 2 := by
  have h1 := z41_n5
  have h0 := z41_n4
  show Nat.nth (fun n => 41 ∣ a n) 5 - Nat.nth (fun n => 41 ∣ a n) 4 = 2
  omega

lemma z41_g5 : gap 41 5 = 17 := by
  have h1 := z41_n6
  have h0 := z41_n5
  show Nat.nth (fun n => 41 ∣ a n) 6 - Nat.nth (fun n => 41 ∣ a n) 5 = 17
  omega

lemma z41_g6 : gap 41 6 = 41 := by
  have h1 := z41_n7
  have h0 := z41_n6
  show Nat.nth (fun n => 41 ∣ a n) 7 - Nat.nth (fun n => 41 ∣ a n) 6 = 41
  omega

lemma z41_g7 : gap 41 7 = 28 := by
  have h1 := z41_n8
  have h0 := z41_n7
  show Nat.nth (fun n => 41 ∣ a n) 8 - Nat.nth (fun n => 41 ∣ a n) 7 = 28
  omega

lemma z41_g8 : gap 41 8 = 54 := by
  have h1 := z41_n9
  have h0 := z41_n8
  show Nat.nth (fun n => 41 ∣ a n) 9 - Nat.nth (fun n => 41 ∣ a n) 8 = 54
  omega

lemma z41_g9 : gap 41 9 = 119 := by
  have h1 := z41_n10
  have h0 := z41_n9
  show Nat.nth (fun n => 41 ∣ a n) 10 - Nat.nth (fun n => 41 ∣ a n) 9 = 119
  omega

lemma z41_g10 : gap 41 10 = 13 := by
  have h1 := z41_n11
  have h0 := z41_n10
  show Nat.nth (fun n => 41 ∣ a n) 11 - Nat.nth (fun n => 41 ∣ a n) 10 = 13
  omega

lemma z41_g11 : gap 41 11 = 9 := by
  have h1 := z41_n12
  have h0 := z41_n11
  show Nat.nth (fun n => 41 ∣ a n) 12 - Nat.nth (fun n => 41 ∣ a n) 11 = 9
  omega

lemma z41_g12 : gap 41 12 = 25 := by
  have h1 := z41_n13
  have h0 := z41_n12
  show Nat.nth (fun n => 41 ∣ a n) 13 - Nat.nth (fun n => 41 ∣ a n) 12 = 25
  omega

lemma z41_per_gap (j : ℕ) : gap 41 (j + 13) = gap 41 j := by
  have h1 := z41_shift (j + 1)
  have h0 := z41_shift j
  show Nat.nth (fun n => 41 ∣ a n) (j + 13 + 1) - Nat.nth (fun n => 41 ∣ a n) (j + 13) = Nat.nth (fun n => 41 ∣ a n) (j + 1) - Nat.nth (fun n => 41 ∣ a n) j
  rw [show j + 13 + 1 = j + 1 + 13 by omega, h1, h0]
  omega

lemma z41_tab (r : ℕ) (hr : r < 13) : gap 41 r = [15, 51, 45, 1, 2, 17, 41, 28, 54, 119, 13, 9, 25].getD r 0 := by
  interval_cases r
  · exact z41_g0
  · exact z41_g1
  · exact z41_g2
  · exact z41_g3
  · exact z41_g4
  · exact z41_g5
  · exact z41_g6
  · exact z41_g7
  · exact z41_g8
  · exact z41_g9
  · exact z41_g10
  · exact z41_g11
  · exact z41_g12

lemma z41_all (j : ℕ) : gap 41 j = [15, 51, 45, 1, 2, 17, 41, 28, 54, 119, 13, 9, 25].getD (j % 13) 0 := by
  rw [gb_mod (gap 41) 13 z41_per_gap j]
  exact z41_tab _ (Nat.mod_lt _ (by norm_num))

end A377117Corrected

open OMA.S_oeis_a377117 A377117Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a377117.main := by
  refine ⟨z_general, ?_⟩
  intro p l hmem
  simp only [reportedPeriods, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fun i => z3_all i
  · exact fun i => z5_all i
  · exact fun i => z11_all i
  · exact fun i => z17_all i
  · exact fun i => z31_all i
  · exact fun i => z41_all i

