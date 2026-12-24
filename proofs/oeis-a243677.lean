import OMAStatements.S_oeis_a243677

import Mathlib

/-!
# OEIS A243677: Weiner's double sum equals a(n+1)

a(N) is the number of hypoplactic classes of 5-parking functions of length N. Write K1, K2 for the two Knuth relations
and Q1, Q2 for the two quartic relations of `HStep`, and ~ for the generated equivalence.

1. Normal form (`p211_swapA`, `p211_swapB`, `p211_split`, by one induction on the length): if z is at least every
   letter of p and some letter of p exceeds x, then p z x ~ p x z; if z exceeds every letter of q and some letter of q
   is at least a, then a z q ~ z a q; hence, for z the largest letter, every word is equivalent to (all copies of z)
   followed by the rest, or to the rest followed by (all copies of z). Repeating this over the letters, every word is
   equivalent to a canonical word built from its letter counts and one bit per letter (`p211M5_norm`).
2. Invariant (`p211_inv`): for u < v with no letter of the word strictly between, the property that some v stands
   before some u is preserved by every `HStep`. On a canonical word these properties are exactly the bits, so two words
   are equivalent iff they have the same letter counts and the same bits; every choice of bits for the letters above the
   smallest one occurs.
3. Being a parking word depends on the letter counts only, and the count vectors c on the letters 1, …, 5N+1 of parking
   words of length N are those with total N and 5(c_1 + … + c_v) ≥ v for v ≤ 5N (`p211_good`). Hence
   2·a(N) = Σ over such c of 2^(number of nonzero entries) (`p211_classes`, N ≥ 1).
4. Cycle lemma on the 5N+1 positions (`p211_cycle`): exactly one rotation of a vector with total N is good, so
   (5N+1)·Σ_good 2^(supp) = Σ_all 2^(supp), and Σ_all 2^(supp) = Σ_k C(5N+1, k+1) C(N−1, k) 2^(k+1) (`p211_all`,
   coefficient of X^N in (1 + 2X/(1−X))^(5N+1)).
5. Identity (`p211_ident`): with G = (1+X)^5 (X+2), Σ_j C(i,j) C(5i+j,n) is the coefficient of X^n in G^i, and
   (G − 2)^(n+1) is divisible by X^(n+1); this turns the double sum into [X^n] G^(n+1) / (2(n+1)), which is the
   closed form of step 4 for N = n + 1.
-/

namespace OeisA243677Corrected
open OMA.S_oeis_a243677

-- ===== M1 =====

-- Module M1 of oeis-a243677: L1 congruence basics and L2 normal form (swap lemmas, split).

-- L1 congruence basics
theorem p211M1_hctx (u v : List ℕ) {x y : List ℕ} (h : HStep x y) :
    HStep (u ++ x ++ v) (u ++ y ++ v) := by
  obtain ⟨u', v', a, b, c, d, h | h | h | h⟩ := h
  · obtain ⟨h1, h2, rfl, rfl⟩ := h
    exact ⟨u ++ u', v' ++ v, a, b, c, d, Or.inl ⟨h1, h2, by simp only [List.append_assoc],
      by simp only [List.append_assoc]⟩⟩
  · obtain ⟨h1, h2, rfl, rfl⟩ := h
    exact ⟨u ++ u', v' ++ v, a, b, c, d, Or.inr (Or.inl ⟨h1, h2, by simp only [List.append_assoc],
      by simp only [List.append_assoc]⟩)⟩
  · obtain ⟨h1, h2, h3, rfl, rfl⟩ := h
    exact ⟨u ++ u', v' ++ v, a, b, c, d, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3,
      by simp only [List.append_assoc], by simp only [List.append_assoc]⟩))⟩
  · obtain ⟨h1, h2, h3, rfl, rfl⟩ := h
    exact ⟨u ++ u', v' ++ v, a, b, c, d, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3,
      by simp only [List.append_assoc], by simp only [List.append_assoc]⟩))⟩

theorem p211_ctx (u v : List ℕ) {x y : List ℕ} (h : Relation.EqvGen HStep x y) :
    Relation.EqvGen HStep (u ++ x ++ v) (u ++ y ++ v) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (p211M1_hctx u v h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem p211M1_hperm {x y : List ℕ} (h : HStep x y) : List.Perm x y := by
  obtain ⟨u, v, a, b, c, d, h | h | h | h⟩ := h
  · obtain ⟨_, _, rfl, rfl⟩ := h
    exact List.Perm.append_right v (List.Perm.append_left u (List.Perm.swap c a [b]))
  · obtain ⟨_, _, rfl, rfl⟩ := h
    exact List.Perm.append_right v (List.Perm.append_left u
      (List.Perm.cons b (List.Perm.swap c a [])))
  · obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact List.Perm.append_right v (List.Perm.append_left u
      ((List.Perm.swap a c [d, b]).trans
        (List.Perm.cons a (List.Perm.cons c (List.Perm.swap b d [])))))
  · obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact List.Perm.append_right v (List.Perm.append_left u
      ((List.Perm.swap d b [a, c]).trans
        (List.Perm.cons d (List.Perm.cons b (List.Perm.swap c a [])))))

theorem p211_perm {x y : List ℕ} (h : Relation.EqvGen HStep x y) : List.Perm x y := by
  induction h with
  | rel x y h => exact p211M1_hperm h
  | refl x => exact List.Perm.refl x
  | symm x y _ ih => exact List.Perm.symm ih
  | trans x y z _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

-- small helpers (implicit arguments, equalities of words as side goals)
theorem p211M1_refl (x : List ℕ) : Relation.EqvGen HStep x x := Relation.EqvGen.refl x

theorem p211M1_symm {x y : List ℕ} (h : Relation.EqvGen HStep x y) :
    Relation.EqvGen HStep y x :=
  Relation.EqvGen.symm _ _ h

theorem p211M1_trans {x y z : List ℕ} (h1 : Relation.EqvGen HStep x y)
    (h2 : Relation.EqvGen HStep y z) : Relation.EqvGen HStep x z :=
  Relation.EqvGen.trans _ _ _ h1 h2

theorem p211M1_ctxe (u v : List ℕ) {x y : List ℕ} (h : Relation.EqvGen HStep x y) {X Y : List ℕ}
    (hX : X = u ++ x ++ v) (hY : Y = u ++ y ++ v) : Relation.EqvGen HStep X Y := by
  rw [hX, hY]
  exact p211_ctx u v h

theorem p211M1_K1 (u v : List ℕ) (a b c : ℕ) (h1 : a ≤ b) (h2 : b < c) {X Y : List ℕ}
    (hX : X = u ++ [a, c, b] ++ v) (hY : Y = u ++ [c, a, b] ++ v) : Relation.EqvGen HStep X Y :=
  Relation.EqvGen.rel _ _ ⟨u, v, a, b, c, 0, Or.inl ⟨h1, h2, hX, hY⟩⟩

theorem p211M1_K2 (u v : List ℕ) (a b c : ℕ) (h1 : a < b) (h2 : b ≤ c) {X Y : List ℕ}
    (hX : X = u ++ [b, a, c] ++ v) (hY : Y = u ++ [b, c, a] ++ v) : Relation.EqvGen HStep X Y :=
  Relation.EqvGen.rel _ _ ⟨u, v, a, b, c, 0, Or.inr (Or.inl ⟨h1, h2, hX, hY⟩)⟩

theorem p211M1_Q1 (u v : List ℕ) (a b c d : ℕ) (h1 : a ≤ b) (h2 : b < c) (h3 : c ≤ d)
    {X Y : List ℕ} (hX : X = u ++ [c, a, d, b] ++ v) (hY : Y = u ++ [a, c, b, d] ++ v) :
    Relation.EqvGen HStep X Y :=
  Relation.EqvGen.rel _ _ ⟨u, v, a, b, c, d, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, hX, hY⟩))⟩

theorem p211M1_Q2 (u v : List ℕ) (a b c d : ℕ) (h1 : a < b) (h2 : b ≤ c) (h3 : c < d)
    {X Y : List ℕ} (hX : X = u ++ [b, d, a, c] ++ v) (hY : Y = u ++ [d, b, c, a] ++ v) :
    Relation.EqvGen HStep X Y :=
  Relation.EqvGen.rel _ _ ⟨u, v, a, b, c, d, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hX, hY⟩))⟩

theorem p211M1_max : ∀ p : List ℕ, p ≠ [] → ∃ z ∈ p, ∀ t ∈ p, t ≤ z := by
  intro p
  induction p with
  | nil => intro h; exact absurd rfl h
  | cons a p ih =>
    intro _
    by_cases hp : p = []
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro t ht
      rw [hp] at ht
      exact le_of_eq (List.mem_singleton.mp ht)
    · obtain ⟨z, hz, hmax⟩ := ih hp
      by_cases haz : a ≤ z
      · refine ⟨z, List.mem_cons_of_mem a hz, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with h | h
        · omega
        · exact hmax t h
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with h | h
        · omega
        · have := hmax t h
          omega

-- the two swap statements, restricted to length at most n
def p211M1_A (n : ℕ) : Prop :=
  ∀ (p : List ℕ) (z x : ℕ), p.length ≤ n → (∀ t ∈ p, t ≤ z) → (∃ b ∈ p, x < b) →
    Relation.EqvGen HStep (p ++ [z, x]) (p ++ [x, z])

def p211M1_B (n : ℕ) : Prop :=
  ∀ (q : List ℕ) (a z : ℕ), q.length ≤ n → (∀ t ∈ q, t < z) → (∃ y ∈ q, a ≤ y) →
    Relation.EqvGen HStep (a :: z :: q) (z :: a :: q)

-- pre l z ~ pre z l  (z moves left across l; a letter of pre is larger than all of l)
theorem p211M1_bubble (n : ℕ) (hA : p211M1_A n) (z : ℕ) :
    ∀ (l pre : List ℕ), (pre ++ l).length ≤ n → (∀ t ∈ pre, t ≤ z) → (∀ t ∈ l, t ≤ z) →
      (∃ b ∈ pre, ∀ t ∈ l, t < b) →
      Relation.EqvGen HStep (pre ++ l ++ [z]) (pre ++ z :: l) := by
  intro l
  induction l with
  | nil =>
    intro pre _ _ _ _
    rw [List.append_nil]
    exact p211M1_refl _
  | cons t l ih =>
    intro pre hl hp hh hb
    obtain ⟨b, hbm, hbl⟩ := hb
    have hl' : pre.length + l.length + 1 ≤ n := by
      simp only [List.length_append, List.length_cons] at hl
      omega
    have htz : t ≤ z := hh t List.mem_cons_self
    have htb : t < b := hbl t List.mem_cons_self
    have s1 : Relation.EqvGen HStep (pre ++ [t] ++ l ++ [z]) (pre ++ [t] ++ z :: l) :=
      ih (pre ++ [t])
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h1
          · exact hp u h1
          · rw [List.mem_singleton.mp h1]; exact htz)
        (fun u hu => hh u (List.mem_cons_of_mem t hu))
        ⟨b, List.mem_append_left _ hbm, fun u hu => hbl u (List.mem_cons_of_mem t hu)⟩
    have s2 : Relation.EqvGen HStep (pre ++ [z, t]) (pre ++ [t, z]) :=
      hA pre z t (by omega) hp ⟨b, hbm, htb⟩
    have s3 : Relation.EqvGen HStep (pre ++ [t] ++ z :: l) (pre ++ z :: t :: l) :=
      p211M1_ctxe [] l (p211M1_symm s2)
          (by simp only [List.append_assoc, List.cons_append, List.nil_append])
          (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    have e : pre ++ t :: l ++ [z] = pre ++ [t] ++ l ++ [z] := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e]
    exact p211M1_trans s1 s3

-- z l y ~ l z y  (z moves right across l; y at the end is at least every letter of l)
theorem p211M1_zacross (n : ℕ) (hB : p211M1_B n) (z y : ℕ) (hy : y < z) :
    ∀ l : List ℕ, l.length ≤ n → (∀ t ∈ l, t ≤ y) →
      Relation.EqvGen HStep (z :: (l ++ [y])) (l ++ [z, y]) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    simp only [List.nil_append]
    exact p211M1_refl _
  | cons t l ih =>
    intro hl hle
    have hl' : l.length + 1 ≤ n := by
      simp only [List.length_cons] at hl
      omega
    have hty : t ≤ y := hle t List.mem_cons_self
    have s1 : Relation.EqvGen HStep (t :: z :: (l ++ [y])) (z :: t :: (l ++ [y])) :=
      hB (l ++ [y]) t z
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h1
          · have := hle u (List.mem_cons_of_mem t h1)
            omega
          · rw [List.mem_singleton.mp h1]; exact hy)
        ⟨y, List.mem_append_right _ (List.mem_singleton.mpr rfl), hty⟩
    have s2 : Relation.EqvGen HStep (t :: z :: (l ++ [y])) (t :: (l ++ [z, y])) :=
      p211M1_ctxe [t] [] (ih (by omega) (fun u hu => hle u (List.mem_cons_of_mem t hu)))
        (by simp only [List.cons_append, List.nil_append, List.append_nil])
            (by simp only [List.cons_append, List.nil_append, List.append_nil])
    have e1 : z :: (t :: l ++ [y]) = z :: t :: (l ++ [y]) := by simp only [List.cons_append]
    have e2 : t :: l ++ [z, y] = t :: (l ++ [z, y]) := by simp only [List.cons_append]
    rw [e1, e2]
    exact p211M1_trans (p211M1_symm s1) s2

-- p' z^m x ~ p' x z^m  (some letter of p' is larger than x)
theorem p211M1_moveX (n : ℕ) (hA : p211M1_A n) (p' : List ℕ) (z x : ℕ)
    (hp : ∀ t ∈ p', t ≤ z) (hb : ∃ b ∈ p', x < b) :
    ∀ m : ℕ, p'.length + m ≤ n + 1 →
      Relation.EqvGen HStep (p' ++ List.replicate m z ++ [x])
        (p' ++ [x] ++ List.replicate m z) := by
  intro m
  induction m with
  | zero =>
    intro _
    have e : List.replicate 0 z = ([] : List ℕ) := rfl
    rw [e, List.append_nil, List.append_nil]
    exact p211M1_refl _
  | succ m ih =>
    intro hl
    obtain ⟨b, hbm, hxb⟩ := hb
    have s1 : Relation.EqvGen HStep (p' ++ List.replicate m z ++ [z, x])
        (p' ++ List.replicate m z ++ [x, z]) :=
      hA (p' ++ List.replicate m z) z x
        (by simp only [List.length_append, List.length_replicate]; omega)
        (by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h1
          · exact hp u h1
          · exact le_of_eq (List.eq_of_mem_replicate h1))
        ⟨b, List.mem_append_left _ hbm, hxb⟩
    have s2 : Relation.EqvGen HStep (p' ++ List.replicate m z ++ [x, z])
        (p' ++ [x] ++ List.replicate m z ++ [z]) :=
      p211M1_ctxe [] [z] (ih (by omega))
          (by simp only [List.append_assoc, List.cons_append, List.nil_append])
          (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    have e1 : p' ++ List.replicate (m + 1) z ++ [x] = p' ++ List.replicate m z ++ [z, x] := by
      simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
    have e2 : p' ++ [x] ++ List.replicate (m + 1) z = p' ++ [x] ++ List.replicate m z ++ [z] := by
      simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
    rw [e1, e2]
    exact p211M1_trans s1 s2

-- z^k z x ~ z x z^k
theorem p211M1_zzx (z x : ℕ) (hx : x < z) :
    ∀ k : ℕ, Relation.EqvGen HStep (List.replicate k z ++ [z, x])
      (z :: x :: List.replicate k z) := by
  intro k
  induction k with
  | zero =>
    have e : List.replicate 0 z = ([] : List ℕ) := rfl
    rw [e, List.nil_append]
    exact p211M1_refl _
  | succ k ih =>
    have s1 : Relation.EqvGen HStep (z :: (List.replicate k z ++ [z, x]))
        (z :: z :: x :: List.replicate k z) :=
      p211M1_ctxe [z] [] ih (by simp only [List.cons_append, List.nil_append, List.append_nil])
          (by simp only [List.cons_append, List.nil_append, List.append_nil])
    have s2 : Relation.EqvGen HStep (z :: x :: z :: List.replicate k z)
        (z :: z :: x :: List.replicate k z) :=
      p211M1_K2 [] (List.replicate k z) x z z hx (le_refl z)
          (by simp only [List.cons_append, List.nil_append])
        (by simp only [List.cons_append, List.nil_append])
    have e1 : List.replicate (k + 1) z ++ [z, x] = z :: (List.replicate k z ++ [z, x]) := by
      simp only [List.replicate_succ, List.cons_append]
    have e2 : z :: x :: List.replicate (k + 1) z = z :: x :: z :: List.replicate k z := by
      simp only [List.replicate_succ]
    rw [e1, e2]
    exact p211M1_trans s1 (p211M1_symm s2)

-- z^(j+1) body z^k ~ z^(j+1+k) body
theorem p211M1_gather (n : ℕ) (hA : p211M1_A n) (z : ℕ) (body : List ℕ)
    (hbody : ∀ t ∈ body, t < z) :
    ∀ k j : ℕ, j + 1 + body.length + k ≤ n + 1 →
      Relation.EqvGen HStep (List.replicate (j + 1) z ++ body ++ List.replicate k z)
        (List.replicate (j + 1 + k) z ++ body) := by
  intro k
  induction k with
  | zero =>
    intro j _
    have e : List.replicate 0 z = ([] : List ℕ) := rfl
    rw [e, List.append_nil, Nat.add_zero]
    exact p211M1_refl _
  | succ k ih =>
    intro j hl
    have s1 : Relation.EqvGen HStep (List.replicate (j + 1) z ++ body ++ [z])
        (List.replicate (j + 1) z ++ z :: body) :=
      p211M1_bubble n hA z body (List.replicate (j + 1) z)
        (by simp only [List.length_append, List.length_replicate]; omega)
        (fun u hu => le_of_eq (List.eq_of_mem_replicate hu))
        (fun u hu => le_of_lt (hbody u hu))
        ⟨z, List.mem_replicate.mpr ⟨Nat.succ_ne_zero j, rfl⟩, hbody⟩
    have s2 : Relation.EqvGen HStep (List.replicate (j + 1) z ++ body ++ List.replicate (k + 1) z)
        (List.replicate (j + 1 + 1) z ++ body ++ List.replicate k z) :=
      p211M1_ctxe [] (List.replicate k z) s1
        (by simp only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append])
        (by
          have e0 : List.replicate (j + 1 + 1) z = List.replicate (j + 1) z ++ [z] :=
            List.replicate_succ'
          rw [e0]
          simp only [List.append_assoc, List.cons_append, List.nil_append])
    have s3 := ih (j + 1) (by omega)
    have e : j + 1 + (k + 1) = j + 1 + 1 + k := by omega
    rw [e]
    exact p211M1_trans s2 s3

-- split for words of length at most n + 1
theorem p211M1_split_of (n : ℕ) (hA : p211M1_A n) (hB : p211M1_B n) (z : ℕ) :
    ∀ w : List ℕ, w.length ≤ n + 1 → (∀ t ∈ w, t ≤ z) →
      (Relation.EqvGen HStep w (List.replicate (w.count z) z ++ w.filter (fun t => t ≠ z)) ∨
       Relation.EqvGen HStep w (w.filter (fun t => t ≠ z) ++ List.replicate (w.count z) z)) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _ _
    left
    have e : List.replicate (([] : List ℕ).count z) z ++ ([] : List ℕ).filter (fun t => t ≠ z)
        = [] := by
      simp only [List.count_nil, List.replicate_zero, List.filter_nil, List.append_nil]
    rw [e]
    exact p211M1_refl _
  | append_singleton p x ih =>
    intro hl hz
    have hlp : p.length ≤ n := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    have hzp : ∀ t ∈ p, t ≤ z := fun t ht => hz t (List.mem_append_left _ ht)
    have hxz : x ≤ z := hz x (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have ih' := ih (by omega) hzp
    have hp'z : ∀ t ∈ p.filter (fun t => t ≠ z), t < z := by
      intro t ht
      have h1 := List.mem_filter.mp ht
      have h2 := hzp t h1.1
      have h3 : t ≠ z := of_decide_eq_true h1.2
      omega
    obtain ⟨m, hm⟩ : ∃ m, m = p.count z := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = p.filter (fun t => t ≠ z) := ⟨_, rfl⟩
    rw [← hm, ← hp'] at ih'
    rw [← hp'] at hp'z
    have hp'le : ∀ t ∈ p', t ≤ z := fun t ht => le_of_lt (hp'z t ht)
    have hlen : p.length = m + p'.length := by
      rcases ih' with h | h
      · have := (p211_perm h).length_eq
        simp only [List.length_append, List.length_replicate] at this
        omega
      · have := (p211_perm h).length_eq
        simp only [List.length_append, List.length_replicate] at this
        omega
    by_cases hx : x = z
    · have hc : (p ++ [x]).count z = m + 1 := by
        rw [hm, hx]
        simp only [List.count_append, List.count_singleton_self]
      have hf : (p ++ [x]).filter (fun t => t ≠ z) = p' := by
        rw [hp', hx]
        simp only [ne_eq, decide_not, List.filter_append, decide_true, Bool.not_true,
          Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, List.filter_nil,
          List.append_nil]
      rw [hc, hf, hx]
      rcases ih' with h | h
      · rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · right
          subst hm0
          exact p211M1_ctxe [] [z] h (by simp only [List.nil_append])
            (by simp only [zero_add, List.replicate_one, List.replicate_zero, List.nil_append])
        · left
          have s1 : Relation.EqvGen HStep (p ++ [z]) (List.replicate m z ++ p' ++ [z]) :=
            p211M1_ctxe [] [z] h (by simp only [List.nil_append])
                (by simp only [List.append_assoc, List.nil_append])
          have s2 : Relation.EqvGen HStep (List.replicate m z ++ p' ++ [z])
              (List.replicate m z ++ z :: p') :=
            p211M1_bubble n hA z p' (List.replicate m z)
              (by simp only [List.length_append, List.length_replicate]; omega)
              (fun u hu => le_of_eq (List.eq_of_mem_replicate hu))
              hp'le
              ⟨z, List.mem_replicate.mpr ⟨by omega, rfl⟩, hp'z⟩
          have e : List.replicate (m + 1) z ++ p' = List.replicate m z ++ z :: p' := by
            simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
          rw [e]
          exact p211M1_trans s1 s2
      · right
        exact p211M1_ctxe [] [z] h (by simp only [List.nil_append])
            (by simp only [List.replicate_succ', List.append_assoc, List.nil_append])
    · have hxlt : x < z := by omega
      have hc : (p ++ [x]).count z = m := by
        rw [hm, List.count_append, List.count_cons_of_ne hx, List.count_nil, Nat.add_zero]
      have hf : (p ++ [x]).filter (fun t => t ≠ z) = p' ++ [x] := by
        rw [hp']
        simp only [ne_eq, decide_not, List.filter_append, hx, decide_false, Bool.not_false,
          List.filter_cons_of_pos, List.filter_nil]
      rw [hc, hf]
      rcases ih' with h | h
      · left
        exact p211M1_ctxe [] [x] h (by simp only [List.nil_append])
            (by simp only [List.append_assoc, List.nil_append])
      · have s1 : Relation.EqvGen HStep (p ++ [x]) (p' ++ List.replicate m z ++ [x]) :=
          p211M1_ctxe [] [x] h (by simp only [List.nil_append])
              (by simp only [List.append_assoc, List.nil_append])
        by_cases hb : ∃ b ∈ p', x < b
        · right
          exact p211M1_trans s1 (p211M1_moveX n hA p' z x hp'le hb m (by omega))
        · have hb' : ∀ t ∈ p', t ≤ x := by
            intro t ht
            by_contra hc2
            exact hb ⟨t, ht, by omega⟩
          left
          rcases m with _ | k
          · exact p211M1_ctxe [] [] s1 (by simp only [List.nil_append, List.append_nil])
              (by simp only [List.replicate_zero, List.nil_append, List.append_nil])
          · have s2 : Relation.EqvGen HStep (p' ++ List.replicate (k + 1) z ++ [x])
                (p' ++ [z, x] ++ List.replicate k z) :=
              p211M1_ctxe p' [] (p211M1_zzx z x hxlt k)
                (by simp only [List.replicate_succ', List.append_assoc, List.cons_append,
                    List.nil_append, List.append_nil])
                    (by simp only [List.append_assoc, List.cons_append, List.nil_append,
                        List.append_nil])
            have s3 : Relation.EqvGen HStep (p' ++ [z, x] ++ List.replicate k z)
                ([z] ++ (p' ++ [x]) ++ List.replicate k z) :=
              p211M1_ctxe [] (List.replicate k z)
                (p211M1_symm (p211M1_zacross n hB z x hxlt p' (by omega) hb'))
                (by simp only [List.append_assoc, List.cons_append, List.nil_append])
                    (by simp only [List.append_assoc, List.cons_append, List.nil_append])
            have s4 := p211M1_gather n hA z (p' ++ [x])
              (by
                intro u hu
                rcases List.mem_append.mp hu with h1 | h1
                · exact hp'z u h1
                · rw [List.mem_singleton.mp h1]; exact hxlt)
              k 0
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            have e0 : List.replicate (0 + 1) z = [z] := rfl
            have e : 0 + 1 + k = k + 1 := by omega
            rw [e0, e] at s4
            exact p211M1_trans s1 (p211M1_trans s2 (p211M1_trans s3 s4))

-- representative ending with its largest letter or with a strict descent
theorem p211M1_erep_of (n : ℕ) (hA : p211M1_A n) (hB : p211M1_B n) :
    ∀ (k : ℕ) (p : List ℕ), p.length = k → p ≠ [] → p.length ≤ n + 1 →
      ∃ p' : List ℕ, Relation.EqvGen HStep p p' ∧
        ((∃ (r : List ℕ) (m : ℕ), p' = r ++ [m] ∧ ∀ t ∈ r, t ≤ m) ∨
         (∃ (r : List ℕ) (s t : ℕ), p' = r ++ [s, t] ∧ t < s)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk hne hl
    obtain ⟨z, hzm, hzmax⟩ := p211M1_max p hne
    have hc : 0 < p.count z := List.count_pos_iff.mpr hzm
    obtain ⟨c, hc'⟩ : ∃ c, p.count z = c + 1 := ⟨p.count z - 1, by omega⟩
    have hlt : ∀ t ∈ p.filter (fun t => t ≠ z), t < z := by
      intro t ht
      have h1 := List.mem_filter.mp ht
      have h2 := hzmax t h1.1
      have h3 : t ≠ z := of_decide_eq_true h1.2
      omega
    rcases p211M1_split_of n hA hB z p hl hzmax with hs | hs
    · rw [hc'] at hs
      obtain ⟨pp, hpp⟩ : ∃ pp, pp = p.filter (fun t => t ≠ z) := ⟨_, rfl⟩
      rw [← hpp] at hs hlt
      have hlen : p.length = c + 1 + pp.length := by
        have := (p211_perm hs).length_eq
        simp only [List.length_append, List.length_replicate] at this
        omega
      by_cases hppe : pp = []
      · refine ⟨_, hs, Or.inl ⟨List.replicate c z, z, ?_, ?_⟩⟩
        · rw [hppe]
          simp only [List.replicate_succ', List.append_nil]
        · intro t ht
          exact le_of_eq (List.eq_of_mem_replicate ht)
      · obtain ⟨ps, hps, hform⟩ := ih pp.length (by omega) pp rfl hppe (by omega)
        have hperm2 := p211_perm hps
        rcases hform with ⟨r, m, hr1, hr⟩ | ⟨r, s, t, hr1, hts⟩
        · subst hr1
          have hmz : m < z :=
            hlt m (hperm2.mem_iff.mpr (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
          have hrl : r.length ≤ n := by
            have := hperm2.length_eq
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            omega
          have s1 := p211M1_zacross n hB z m hmz r hrl hr
          refine ⟨List.replicate c z ++ r ++ [z, m], ?_,
            Or.inr ⟨List.replicate c z ++ r, z, m, rfl, hmz⟩⟩
          have s2 : Relation.EqvGen HStep (List.replicate (c + 1) z ++ pp)
              (List.replicate (c + 1) z ++ (r ++ [m])) :=
            p211M1_ctxe (List.replicate (c + 1) z) [] hps (by simp only [List.append_nil])
              (by simp only [List.append_nil])
          have s3 : Relation.EqvGen HStep (List.replicate (c + 1) z ++ (r ++ [m]))
              (List.replicate c z ++ r ++ [z, m]) :=
            p211M1_ctxe (List.replicate c z) [] s1
                (by simp only [List.replicate_succ', List.append_assoc, List.cons_append,
                    List.nil_append, List.append_nil])
              (by simp only [List.append_assoc, List.append_nil])
          exact p211M1_trans hs (p211M1_trans s2 s3)
        · subst hr1
          refine ⟨List.replicate (c + 1) z ++ r ++ [s, t], ?_,
            Or.inr ⟨List.replicate (c + 1) z ++ r, s, t, rfl, hts⟩⟩
          exact p211M1_trans hs (p211M1_ctxe (List.replicate (c + 1) z) [] hps
            (by simp only [List.append_nil]) (by simp only [List.append_assoc, List.append_nil]))
    · rw [hc'] at hs
      refine ⟨_, hs, Or.inl ⟨p.filter (fun t => t ≠ z) ++ List.replicate c z, z, ?_, ?_⟩⟩
      · simp only [List.replicate_succ', List.append_assoc]
      · intro t ht
        rcases List.mem_append.mp ht with h1 | h1
        · exact hzmax t (List.mem_filter.mp h1).1
        · exact le_of_eq (List.eq_of_mem_replicate h1)

-- representative starting with all copies of its largest letter or with a weak ascent
theorem p211M1_prep_of (n : ℕ) (hA : p211M1_A n) (hB : p211M1_B n) :
    ∀ (k : ℕ) (q : List ℕ), q.length = k → q ≠ [] → q.length ≤ n + 1 →
      ∃ q' : List ℕ, Relation.EqvGen HStep q q' ∧
        ((∃ (y j : ℕ) (r : List ℕ), q' = List.replicate (j + 1) y ++ r ∧ ∀ t ∈ r, t < y) ∨
         (∃ (t s : ℕ) (r : List ℕ), q' = t :: s :: r ∧ t ≤ s)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro q hk hne hl
    obtain ⟨z, hzm, hzmax⟩ := p211M1_max q hne
    have hc : 0 < q.count z := List.count_pos_iff.mpr hzm
    obtain ⟨c, hc'⟩ : ∃ c, q.count z = c + 1 := ⟨q.count z - 1, by omega⟩
    have hlt : ∀ t ∈ q.filter (fun t => t ≠ z), t < z := by
      intro t ht
      have h1 := List.mem_filter.mp ht
      have h2 := hzmax t h1.1
      have h3 : t ≠ z := of_decide_eq_true h1.2
      omega
    rcases p211M1_split_of n hA hB z q hl hzmax with hs | hs
    · rw [hc'] at hs
      exact ⟨_, hs, Or.inl ⟨z, c, _, rfl, hlt⟩⟩
    · rw [hc'] at hs
      obtain ⟨qq, hqq⟩ : ∃ qq, qq = q.filter (fun t => t ≠ z) := ⟨_, rfl⟩
      rw [← hqq] at hs hlt
      have hlen : q.length = qq.length + (c + 1) := by
        have := (p211_perm hs).length_eq
        simp only [List.length_append, List.length_replicate] at this
        omega
      by_cases hqqe : qq = []
      · refine ⟨_, hs, Or.inl ⟨z, c, [], ?_, ?_⟩⟩
        · rw [hqqe]
          simp only [List.nil_append, List.append_nil]
        · intro t ht
          cases ht
      · obtain ⟨qs, hqs, hform⟩ := ih qq.length (by omega) qq rfl hqqe (by omega)
        have hperm2 := p211_perm hqs
        have s0 : Relation.EqvGen HStep q (qs ++ List.replicate (c + 1) z) :=
          p211M1_trans hs (p211M1_ctxe [] (List.replicate (c + 1) z) hqs
              (by simp only [List.nil_append])
            (by simp only [List.nil_append]))
        rcases hform with ⟨y, j, r, hr1, hr⟩ | ⟨t, s, r, hr1, hts⟩
        · subst hr1
          have hyz : y < z :=
            hlt y (hperm2.mem_iff.mpr (List.mem_append_left _
              (List.mem_replicate.mpr ⟨Nat.succ_ne_zero j, rfl⟩)))
          have hrz : ∀ t ∈ r, t ≤ z := fun t ht =>
            le_of_lt (hlt t (hperm2.mem_iff.mpr (List.mem_append_right _ ht)))
          have hlen2 := hperm2.length_eq
          have s1 : Relation.EqvGen HStep (List.replicate (j + 1) y ++ r ++ [z])
              (List.replicate (j + 1) y ++ z :: r) :=
            p211M1_bubble n hA z r (List.replicate (j + 1) y)
              (by rw [← hlen2]; omega)
              (fun u hu => by rw [List.eq_of_mem_replicate hu]; exact le_of_lt hyz)
              hrz
              ⟨y, List.mem_replicate.mpr ⟨Nat.succ_ne_zero j, rfl⟩, hr⟩
          have s2 : Relation.EqvGen HStep
              (List.replicate (j + 1) y ++ r ++ List.replicate (c + 1) z)
              (List.replicate (j + 1) y ++ z :: r ++ List.replicate c z) :=
            p211M1_ctxe [] (List.replicate c z) s1
                (by simp only [List.replicate_succ, List.append_assoc, List.cons_append,
                    List.nil_append])
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
          refine ⟨_, p211M1_trans s0 s2, Or.inr ?_⟩
          rcases j with _ | j
          · have e : List.replicate (0 + 1) y ++ z :: r ++ List.replicate c z =
                y :: z :: (r ++ List.replicate c z) := by
              simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
                  List.nil_append]
            exact ⟨y, z, r ++ List.replicate c z, e, le_of_lt hyz⟩
          · exact ⟨y, y, List.replicate j y ++ z :: r ++ List.replicate c z,
              by simp only [List.replicate_succ, List.append_assoc, List.cons_append], le_refl y⟩
        · subst hr1
          have e : t :: s :: r ++ List.replicate (c + 1) z =
              t :: s :: (r ++ List.replicate (c + 1) z) := by
            simp only [List.cons_append]
          exact ⟨_, s0, Or.inr ⟨t, s, r ++ List.replicate (c + 1) z, e, hts⟩⟩

theorem p211M1_stepA (n : ℕ) (hA : p211M1_A n) (hB : p211M1_B n) : p211M1_A (n + 1) := by
  intro p z x hl hz hb
  obtain ⟨b, hbm, hxb⟩ := hb
  have hne : p ≠ [] := by
    intro h
    rw [h] at hbm
    cases hbm
  obtain ⟨p', hpp', hform⟩ := p211M1_erep_of n hA hB p.length p rfl hne hl
  have hperm := p211_perm hpp'
  have hz' : ∀ t ∈ p', t ≤ z := fun t ht => hz t (hperm.mem_iff.mpr ht)
  have hbm' : b ∈ p' := hperm.mem_iff.mp hbm
  have hlen := hperm.length_eq
  have hbz : b ≤ z := hz b hbm
  suffices h : Relation.EqvGen HStep (p' ++ [z, x]) (p' ++ [x, z]) from
    p211M1_trans (p211M1_ctxe [] [z, x] hpp' (by simp only [List.nil_append])
        (by simp only [List.nil_append]))
      (p211M1_trans h (p211M1_symm (p211M1_ctxe [] [x, z] hpp' (by simp only [List.nil_append])
        (by simp only [List.nil_append]))))
  rcases hform with ⟨r, m, hr1, hr⟩ | ⟨r, s, t, hr1, hts⟩
  · subst hr1
    have hxm : x < m := by
      rcases List.mem_append.mp hbm' with h1 | h1
      · have := hr b h1
        omega
      · have := List.mem_singleton.mp h1
        omega
    have hmz : m ≤ z := hz' m (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact p211M1_symm (p211M1_K2 r [] x m z hxm hmz
        (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
        (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]))
  · subst hr1
    have hsz : s ≤ z := hz' s (List.mem_append_right _ List.mem_cons_self)
    have htz : t ≤ z :=
      hz' t (List.mem_append_right _ (List.mem_cons_of_mem s List.mem_cons_self))
    have hrz : ∀ u ∈ r, u ≤ z := fun u hu => hz' u (List.mem_append_left _ hu)
    have hrl : r.length + 2 ≤ n + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    by_cases htx : x < t
    · exact p211M1_symm (p211M1_K2 (r ++ [s]) [] x t z htx htz
        (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
        (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]))
    · by_cases hsx : x < s
      · have s1 : Relation.EqvGen HStep (r ++ [s, t] ++ [z, x]) (r ++ [t, s, x, z]) :=
          p211M1_Q1 r [] t x s z (by omega) hsx hsz
              (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
              (by simp only [List.append_nil])
        have s2 : Relation.EqvGen HStep (r ++ [t, s, x, z]) (r ++ [s, t] ++ [x, z]) :=
          p211M1_K1 r [z] t x s (by omega) hsx
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        exact p211M1_trans s1 s2
      · have hbr : b ∈ r := by
          rcases List.mem_append.mp hbm' with h1 | h1
          · exact h1
          · rcases List.mem_cons.mp h1 with h2 | h2
            · omega
            · have := List.mem_singleton.mp h2
              omega
        have hxz : x < z := by omega
        have s1 : Relation.EqvGen HStep (r ++ [s, t] ++ [z, x]) (r ++ [s, z, t, x]) :=
          p211M1_K2 r [x] t s z hts hsz
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        have s2 : Relation.EqvGen HStep (r ++ [s, z, t, x]) (r ++ [z, s, x, t]) :=
          p211M1_Q2 r [] t s x z hts (by omega) hxz (by simp only [List.append_nil])
              (by simp only [List.append_nil])
        have s3 : Relation.EqvGen HStep (r ++ [z, s, x, t]) (r ++ [s, z, x, t]) :=
          p211M1_ctxe [] [x, t] (hA r z s (by omega) hrz ⟨b, hbr, by omega⟩)
            (by simp only [List.append_assoc, List.cons_append, List.nil_append])
                (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        have s4 : Relation.EqvGen HStep (r ++ [s, z, x, t]) (r ++ [s, x, z, t]) :=
          p211M1_ctxe [] [t]
            (hA (r ++ [s]) z x
              (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              (by
                intro u hu
                rcases List.mem_append.mp hu with h1 | h1
                · exact hrz u h1
                · rw [List.mem_singleton.mp h1]; exact hsz)
              ⟨b, List.mem_append_left _ hbr, hxb⟩)
            (by simp only [List.append_assoc, List.cons_append, List.nil_append])
                (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        have s5 : Relation.EqvGen HStep (r ++ [s, x, t, z]) (r ++ [s, x, z, t]) :=
          p211M1_K2 (r ++ [s]) [] t x z (by omega) (by omega)
              (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
            (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
        have s6 : Relation.EqvGen HStep (r ++ [s, t] ++ [x, z]) (r ++ [s, x, t, z]) :=
          p211M1_K2 r [z] t s x hts (by omega)
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        exact p211M1_trans s1 (p211M1_trans s2 (p211M1_trans s3 (p211M1_trans s4
          (p211M1_trans (p211M1_symm s5) (p211M1_symm s6)))))

theorem p211M1_stepB (n : ℕ) (hA : p211M1_A n) (hB : p211M1_B n) : p211M1_B (n + 1) := by
  intro q a z hl hz hy
  obtain ⟨y, hym, hay⟩ := hy
  have hne : q ≠ [] := by
    intro h
    rw [h] at hym
    cases hym
  obtain ⟨q', hqq', hform⟩ := p211M1_prep_of n hA hB q.length q rfl hne hl
  have hperm := p211_perm hqq'
  have hz' : ∀ t ∈ q', t < z := fun t ht => hz t (hperm.mem_iff.mpr ht)
  have hym' : y ∈ q' := hperm.mem_iff.mp hym
  have hlen := hperm.length_eq
  have hyz : y < z := hz y hym
  suffices h : Relation.EqvGen HStep (a :: z :: q') (z :: a :: q') from
    p211M1_trans (p211M1_ctxe [a, z] [] hqq'
        (by simp only [List.cons_append, List.nil_append, List.append_nil])
        (by simp only [List.cons_append, List.nil_append, List.append_nil]))
      (p211M1_trans h (p211M1_symm (p211M1_ctxe [z, a] [] hqq'
          (by simp only [List.cons_append, List.nil_append, List.append_nil])
        (by simp only [List.cons_append, List.nil_append, List.append_nil]))))
  rcases hform with ⟨y0, j, r, hr1, hr⟩ | ⟨t, s, r, hr1, hts⟩
  · subst hr1
    have hay0 : a ≤ y0 := by
      rcases List.mem_append.mp hym' with h1 | h1
      · have := List.eq_of_mem_replicate h1
        omega
      · have := hr y h1
        omega
    have hy0z : y0 < z :=
      hz' y0 (List.mem_append_left _ (List.mem_replicate.mpr ⟨Nat.succ_ne_zero j, rfl⟩))
    exact p211M1_K1 [] (List.replicate j y0 ++ r) a y0 z hay0 hy0z
      (by simp only [List.replicate_succ, List.cons_append, List.nil_append])
          (by simp only [List.replicate_succ, List.cons_append, List.nil_append])
  · subst hr1
    have htz : t < z := hz' t List.mem_cons_self
    have hsz : s < z := hz' s (List.mem_cons_of_mem t List.mem_cons_self)
    have hrz : ∀ u ∈ r, u < z :=
      fun u hu => hz' u (List.mem_cons_of_mem t (List.mem_cons_of_mem s hu))
    have hrl : r.length + 2 ≤ n + 1 := by
      simp only [List.length_cons] at hlen
      omega
    by_cases hat : a ≤ t
    · exact p211M1_K1 [] (s :: r) a t z hat htz (by simp only [List.cons_append, List.nil_append])
        (by simp only [List.cons_append, List.nil_append])
    · by_cases has : a ≤ s
      · have s1 : Relation.EqvGen HStep (a :: z :: t :: s :: r) (z :: a :: s :: t :: r) :=
          p211M1_Q2 [] r t a s z (by omega) has hsz
              (by simp only [List.cons_append, List.nil_append])
              (by simp only [List.cons_append, List.nil_append])
        have s2 : Relation.EqvGen HStep (z :: a :: t :: s :: r) (z :: a :: s :: t :: r) :=
          p211M1_K2 [z] r t a s (by omega) has (by simp only [List.cons_append, List.nil_append])
              (by simp only [List.cons_append, List.nil_append])
        exact p211M1_trans s1 (p211M1_symm s2)
      · have hyr : y ∈ r := by
          rcases List.mem_cons.mp hym' with h1 | h1
          · omega
          · rcases List.mem_cons.mp h1 with h2 | h2
            · omega
            · exact h2
        have s1 : Relation.EqvGen HStep (a :: t :: z :: s :: r) (a :: z :: t :: s :: r) :=
          p211M1_K1 [a] r t s z hts hsz (by simp only [List.cons_append, List.nil_append])
              (by simp only [List.cons_append, List.nil_append])
        have s2 : Relation.EqvGen HStep (a :: t :: z :: s :: r) (t :: a :: s :: z :: r) :=
          p211M1_Q1 [] r t s a z hts (by omega) (by omega)
              (by simp only [List.cons_append, List.nil_append])
            (by simp only [List.cons_append, List.nil_append])
        have s3 : Relation.EqvGen HStep (t :: a :: s :: z :: r) (t :: a :: z :: s :: r) :=
          p211M1_ctxe [t, a] [] (hB r s z (by omega) hrz ⟨y, hyr, by omega⟩)
            (by simp only [List.cons_append, List.nil_append, List.append_nil])
                (by simp only [List.cons_append, List.nil_append, List.append_nil])
        have s4 : Relation.EqvGen HStep (t :: a :: z :: s :: r) (t :: z :: a :: s :: r) :=
          p211M1_ctxe [t] []
            (hB (s :: r) a z (by simp only [List.length_cons]; omega)
              (by
                intro u hu
                rcases List.mem_cons.mp hu with h1 | h1
                · rw [h1]; exact hsz
                · exact hrz u h1)
              ⟨y, List.mem_cons_of_mem s hyr, hay⟩)
            (by simp only [List.cons_append, List.nil_append, List.append_nil])
                (by simp only [List.cons_append, List.nil_append, List.append_nil])
        have s5 : Relation.EqvGen HStep (t :: z :: a :: s :: r) (z :: t :: a :: s :: r) :=
          p211M1_K1 [] (s :: r) t a z (by omega) (by omega)
              (by simp only [List.cons_append, List.nil_append])
            (by simp only [List.cons_append, List.nil_append])
        have s6 : Relation.EqvGen HStep (z :: t :: a :: s :: r) (z :: a :: t :: s :: r) :=
          p211M1_K1 [z] r t s a hts (by omega) (by simp only [List.cons_append, List.nil_append])
              (by simp only [List.cons_append, List.nil_append])
        exact p211M1_trans (p211M1_symm s1) (p211M1_trans s2 (p211M1_trans s3
          (p211M1_trans s4 (p211M1_trans s5 s6))))

theorem p211M1_all : ∀ n : ℕ, p211M1_A n ∧ p211M1_B n := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro p z x hl _ hb
      obtain ⟨b, hbm, _⟩ := hb
      rcases p with _ | ⟨c, p⟩
      · cases hbm
      · simp only [List.length_cons] at hl
        omega
    · intro q a z hl _ hy
      obtain ⟨y, hym, _⟩ := hy
      rcases q with _ | ⟨c, q⟩
      · cases hym
      · simp only [List.length_cons] at hl
        omega
  | succ n ih => exact ⟨p211M1_stepA n ih.1 ih.2, p211M1_stepB n ih.1 ih.2⟩

-- L2 normal form: the interface lemmas
theorem p211_swapA (p : List ℕ) (z x : ℕ) (hz : ∀ t ∈ p, t ≤ z) (hb : ∃ b ∈ p, x < b) :
    Relation.EqvGen HStep (p ++ [z, x]) (p ++ [x, z]) := by
  exact (p211M1_all p.length).1 p z x (le_refl _) hz hb
theorem p211_swapB (q : List ℕ) (a z : ℕ) (hz : ∀ t ∈ q, t < z) (hy : ∃ y ∈ q, a ≤ y) :
    Relation.EqvGen HStep (a :: z :: q) (z :: a :: q) := by
  exact (p211M1_all q.length).2 q a z (le_refl _) hz hy
theorem p211_split (w : List ℕ) (z : ℕ) (hz : ∀ t ∈ w, t ≤ z) :
    Relation.EqvGen HStep w (List.replicate (w.count z) z ++ w.filter (fun t => t ≠ z)) ∨
    Relation.EqvGen HStep w (w.filter (fun t => t ≠ z) ++ List.replicate (w.count z) z) := by
  exact p211M1_split_of w.length (p211M1_all w.length).1 (p211M1_all w.length).2 z w
    (Nat.le_succ _) hz


-- ===== M2 =====

-- M2 (L3): the invariant `some v stands before some u`

theorem p211M2_nil (v u : ℕ) : ¬ List.Sublist [v, u] ([] : List ℕ) := by
  intro h
  have h2 := List.Sublist.length_le h
  simp only [List.length_cons, List.length_nil] at h2
  omega

theorem p211M2_cons (v u h : ℕ) (t : List ℕ) :
    List.Sublist [v, u] (h :: t) ↔ (v = h ∧ u ∈ t) ∨ List.Sublist [v, u] t := by
  constructor
  · intro hs
    cases hs with
    | cons _ h1 => exact Or.inr h1
    | cons_cons _ h1 => exact Or.inl ⟨rfl, List.singleton_sublist.mp h1⟩
  · rintro (⟨rfl, hu⟩ | hs)
    · exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hu)
    · exact List.Sublist.cons _ hs

theorem p211M2_app (v u : ℕ) (r s : List ℕ) :
    List.Sublist [v, u] (r ++ s) ↔
      List.Sublist [v, u] r ∨ (v ∈ r ∧ u ∈ s) ∨ List.Sublist [v, u] s := by
  induction r with
  | nil =>
    simp only [List.nil_append, List.not_mem_nil, false_and, false_or, iff_or_self]
    intro h
    exact absurd h (p211M2_nil v u)
  | cons h t ih =>
    rw [List.cons_append, p211M2_cons, p211M2_cons, ih]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨rfl, hu | hu⟩ | hs | ⟨hv, hu⟩ | hs)
      · exact Or.inl (Or.inl ⟨rfl, hu⟩)
      · exact Or.inr (Or.inl ⟨Or.inl rfl, hu⟩)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr (Or.inl ⟨Or.inr hv, hu⟩)
      · exact Or.inr (Or.inr hs)
    · rintro ((⟨rfl, hu⟩ | hs) | ⟨rfl | hv, hu⟩ | hs)
      · exact Or.inl ⟨rfl, Or.inl hu⟩
      · exact Or.inr (Or.inl hs)
      · exact Or.inl ⟨rfl, Or.inr hu⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))
      · exact Or.inr (Or.inr (Or.inr hs))

theorem p211M2_win (v u : ℕ) (p s W W' : List ℕ) (hm : ∀ t : ℕ, t ∈ W ↔ t ∈ W')
    (hst : List.Sublist [v, u] W ↔ List.Sublist [v, u] W') :
    List.Sublist [v, u] (p ++ W ++ s) ↔ List.Sublist [v, u] (p ++ W' ++ s) := by
  rw [p211M2_app v u (p ++ W) s, p211M2_app v u (p ++ W') s, p211M2_app v u p W,
    p211M2_app v u p W']
  simp only [List.mem_append, hm, hst]

theorem p211M2_memwin (p s W W' : List ℕ) (hm : ∀ t : ℕ, t ∈ W ↔ t ∈ W') (t : ℕ) :
    t ∈ p ++ W ++ s ↔ t ∈ p ++ W' ++ s := by
  simp only [List.mem_append, hm]

theorem p211M2_mem3 (t a b c : ℕ) : t ∈ [a, b, c] ↔ t = a ∨ t = b ∨ t = c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]

theorem p211M2_mem4 (t a b c d : ℕ) : t ∈ [a, b, c, d] ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]

theorem p211M2_st3 (v u a b c : ℕ) :
    List.Sublist [v, u] [a, b, c] ↔ (v = a ∧ (u = b ∨ u = c)) ∨ (v = b ∧ u = c) := by
  simp only [p211M2_cons, p211M2_nil, List.mem_cons, List.not_mem_nil, or_false, and_false]

theorem p211M2_st4 (v u a b c d : ℕ) :
    List.Sublist [v, u] [a, b, c, d] ↔
      (v = a ∧ (u = b ∨ u = c ∨ u = d)) ∨ (v = b ∧ (u = c ∨ u = d)) ∨ (v = c ∧ u = d) := by
  simp only [p211M2_cons, p211M2_nil, List.mem_cons, List.not_mem_nil, or_false, and_false]

theorem p211M2_mem {x y : List ℕ} (h : HStep x y) (t : ℕ) : t ∈ x ↔ t ∈ y := by
  obtain ⟨p, s, a, b, c, d, h⟩ := h
  rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · refine p211M2_memwin p s _ _ ?_ t
    intro t
    rw [p211M2_mem3, p211M2_mem3]
    tauto
  · refine p211M2_memwin p s _ _ ?_ t
    intro t
    rw [p211M2_mem3, p211M2_mem3]
    tauto
  · refine p211M2_memwin p s _ _ ?_ t
    intro t
    rw [p211M2_mem4, p211M2_mem4]
    tauto
  · refine p211M2_memwin p s _ _ ?_ t
    intro t
    rw [p211M2_mem4, p211M2_mem4]
    tauto

theorem p211_inv {x y : List ℕ} (h : HStep x y) {u v : ℕ} (huv : u < v)
    (hgap : ∀ t ∈ x, t ≤ u ∨ v ≤ t) : List.Sublist [v, u] x ↔ List.Sublist [v, u] y := by
  obtain ⟨p, s, a, b, c, d, h⟩ := h
  rcases h with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, h3, rfl, rfl⟩ |
    ⟨h1, h2, h3, rfl, rfl⟩
  · have hb : b ≤ u ∨ v ≤ b := hgap b (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])
    refine p211M2_win v u p s _ _ ?_ ?_
    · intro t
      rw [p211M2_mem3, p211M2_mem3]
      tauto
    · rw [p211M2_st3, p211M2_st3]
      omega
  · have hb : b ≤ u ∨ v ≤ b := hgap b (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])
    refine p211M2_win v u p s _ _ ?_ ?_
    · intro t
      rw [p211M2_mem3, p211M2_mem3]
      tauto
    · rw [p211M2_st3, p211M2_st3]
      omega
  · have hb : b ≤ u ∨ v ≤ b := hgap b (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])
    have hc : c ≤ u ∨ v ≤ c := hgap c (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])
    refine p211M2_win v u p s _ _ ?_ ?_
    · intro t
      rw [p211M2_mem4, p211M2_mem4]
      tauto
    · rw [p211M2_st4, p211M2_st4]
      omega
  · have hb : b ≤ u ∨ v ≤ b := hgap b (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])
    have hc : c ≤ u ∨ v ≤ c := hgap c (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])
    refine p211M2_win v u p s _ _ ?_ ?_
    · intro t
      rw [p211M2_mem4, p211M2_mem4]
      tauto
    · rw [p211M2_st4, p211M2_st4]
      omega

theorem p211M2_mem_eqv {x y : List ℕ} (h : Relation.EqvGen HStep x y) (t : ℕ) :
    t ∈ x ↔ t ∈ y := by
  induction h with
  | rel x y h => exact p211M2_mem h t
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem p211M2_inv_eqv {x y : List ℕ} (h : Relation.EqvGen HStep x y) {u v : ℕ} (huv : u < v)
    (hgap : ∀ t ∈ x, t ≤ u ∨ v ≤ t) : List.Sublist [v, u] x ↔ List.Sublist [v, u] y := by
  induction h with
  | rel x y h => exact p211_inv h huv hgap
  | refl x => exact Iff.rfl
  | symm x y h ih =>
    exact (ih (fun t ht => hgap t ((p211M2_mem_eqv h t).mp ht))).symm
  | trans x y z h1 _ ih1 ih2 =>
    exact (ih1 hgap).trans (ih2 (fun t ht => hgap t ((p211M2_mem_eqv h1 t).mpr ht)))

theorem p211M2_inv_eqv' {x y : List ℕ} (h : Relation.EqvGen HStep x y) {u v : ℕ} (huv : u < v)
    (hgap : ∀ t ∈ y, t ≤ u ∨ v ≤ t) : List.Sublist [v, u] x ↔ List.Sublist [v, u] y :=
  p211M2_inv_eqv h huv (fun t ht => hgap t ((p211M2_mem_eqv h t).mp ht))



-- ===== M3 =====

-- L4 classes: count vectors c : Fin (5 N + 1) → ℕ of parking multisets
def p211_good (N : ℕ) (c : Fin (5 * N + 1) → ℕ) : Prop :=
  (∑ i, c i) = N ∧ ∀ v : Fin (5 * N + 1), (v : ℕ) < 5 * N →
    (v : ℕ) + 1 ≤ 5 * ∑ i ∈ Finset.univ.filter (fun i : Fin (5 * N + 1) => i ≤ v), c i

-- ===== module M3: cycle lemma =====
-- periodic extension of a vector on Fin (n + 1), its prefix sums, rotation, weight
def p211M3_ext {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) : ℕ :=
  c ⟨t % (n + 1), Nat.mod_lt t (Nat.succ_pos n)⟩

def p211M3_S {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, p211M3_ext c k

def p211M3_rot {n : ℕ} (j : Fin (n + 1)) (c : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  fun i => c (i + j)

def p211M3_w {n : ℕ} (c : Fin (n + 1) → ℕ) : ℕ :=
  2 ^ (Finset.univ.filter (fun i => c i ≠ 0)).card

theorem p211M3_ext_add {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) :
    p211M3_ext c (n + 1 + t) = p211M3_ext c t := by
  unfold p211M3_ext
  congr 1
  apply Fin.ext
  show (n + 1 + t) % (n + 1) = t % (n + 1)
  exact Nat.add_mod_left (n + 1) t

theorem p211M3_ext_val {n : ℕ} (c : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    p211M3_ext c (i : ℕ) = c i := by
  unfold p211M3_ext
  congr 1
  apply Fin.ext
  show (i : ℕ) % (n + 1) = (i : ℕ)
  exact Nat.mod_eq_of_lt i.isLt

theorem p211M3_S_period {n : ℕ} (c : Fin (n + 1) → ℕ) :
    p211M3_S c (n + 1) = ∑ i, c i := by
  unfold p211M3_S
  rw [← Fin.sum_univ_eq_sum_range (fun k => p211M3_ext c k) (n + 1)]
  exact Finset.sum_congr rfl (fun i _ => p211M3_ext_val c i)

theorem p211M3_S_add {n : ℕ} (c : Fin (n + 1) → ℕ) (t : ℕ) :
    p211M3_S c (n + 1 + t) = (∑ i, c i) + p211M3_S c t := by
  rw [← p211M3_S_period c]
  unfold p211M3_S
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => p211M3_ext_add c k)

theorem p211M3_rot_ext {n : ℕ} (j : Fin (n + 1)) (c : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    p211M3_rot j c i = p211M3_ext c ((j : ℕ) + (i : ℕ)) := by
  unfold p211M3_rot p211M3_ext
  congr 1
  apply Fin.ext
  show ((i + j : Fin (n + 1)) : ℕ) = ((j : ℕ) + (i : ℕ)) % (n + 1)
  rw [Fin.val_add, Nat.add_comm]

theorem p211M3_window {n : ℕ} (j v : Fin (n + 1)) (c : Fin (n + 1) → ℕ) :
    p211M3_S c ((j : ℕ) + ((v : ℕ) + 1)) =
      p211M3_S c (j : ℕ) + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ v), p211M3_rot j c i := by
  unfold p211M3_S
  rw [Finset.sum_range_add]
  congr 1
  rw [Finset.sum_filter]
  have h1 : ∀ i : Fin (n + 1), (if i ≤ v then p211M3_rot j c i else 0) =
      (fun k : ℕ => if k ≤ (v : ℕ) then p211M3_ext c ((j : ℕ) + k) else 0) (i : ℕ) := by
    intro i
    show (if i ≤ v then p211M3_rot j c i else 0) =
      (if (i : ℕ) ≤ (v : ℕ) then p211M3_ext c ((j : ℕ) + (i : ℕ)) else 0)
    by_cases h : i ≤ v
    · rw [if_pos h, if_pos (Fin.le_def.1 h), p211M3_rot_ext]
    · rw [if_neg h, if_neg (fun h' => h (Fin.le_def.2 h'))]
  rw [Finset.sum_congr rfl (fun i _ => h1 i),
    Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ (v : ℕ) then p211M3_ext c ((j : ℕ) + k) else 0) (n + 1),
    ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_range, Finset.mem_filter]
  have := v.isLt
  omega

theorem p211M3_sum_rot {n : ℕ} (j : Fin (n + 1)) (c : Fin (n + 1) → ℕ) :
    ∑ i, p211M3_rot j c i = ∑ i, c i :=
  Equiv.sum_comp (Equiv.addRight j) c

theorem p211M3_w_rot {n : ℕ} (j : Fin (n + 1)) (c : Fin (n + 1) → ℕ) :
    p211M3_w (p211M3_rot j c) = p211M3_w c := by
  unfold p211M3_w
  congr 1
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Equiv.addRight j) (fun i => if c i ≠ 0 then 1 else 0)

theorem p211M3_rot_rot {n : ℕ} (j : Fin (n + 1)) (c : Fin (n + 1) → ℕ) :
    p211M3_rot j (p211M3_rot (-j) c) = c := by
  funext i
  show c (i + j + -j) = c i
  rw [add_neg_cancel_right]

theorem p211M3_rot_rot' {n : ℕ} (j : Fin (n + 1)) (c : Fin (n + 1) → ℕ) :
    p211M3_rot (-j) (p211M3_rot j c) = c := by
  funext i
  show c (i + -j + j) = c i
  rw [neg_add_cancel_right]

-- the parking condition of a rotation in terms of the prefix sums
theorem p211M3_good_iff (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (j : Fin (5 * N + 1)) :
    p211_good N (p211M3_rot j c) ↔
      ((∑ i, c i) = N ∧ ∀ u : ℕ, 1 ≤ u → u ≤ 5 * N →
        u + 5 * p211M3_S c (j : ℕ) ≤ 5 * p211M3_S c ((j : ℕ) + u)) := by
  unfold p211_good
  rw [p211M3_sum_rot]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro u hu1 hu2
    have h3 := h2 ⟨u - 1, by omega⟩ (by show u - 1 < 5 * N; omega)
    have h4 := p211M3_window j ⟨u - 1, by omega⟩ c
    have h6 : u - 1 + 1 = u := by omega
    simp only [h6] at h3 h4
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro v hv
    have h3 := h2 ((v : ℕ) + 1) (by omega) (by omega)
    have h4 := p211M3_window j v c
    omega

-- uniqueness of the parking rotation
theorem p211M3_uniq_lt (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (hc : (∑ i, c i) = N) (j j' : ℕ)
    (hjj : j < j') (hj' : j' < 5 * N + 1)
    (h1 : ∀ u : ℕ, 1 ≤ u → u ≤ 5 * N → u + 5 * p211M3_S c j ≤ 5 * p211M3_S c (j + u))
    (h2 : ∀ u : ℕ, 1 ≤ u → u ≤ 5 * N → u + 5 * p211M3_S c j' ≤ 5 * p211M3_S c (j' + u)) : False := by
  have a1 := h1 (j' - j) (by omega) (by omega)
  have a2 := h2 (5 * N + 1 + j - j') (by omega) (by omega)
  have e1 : j + (j' - j) = j' := by omega
  have e2 : j' + (5 * N + 1 + j - j') = 5 * N + 1 + j := by omega
  rw [e1] at a1
  rw [e2, p211M3_S_add, hc] at a2
  omega

-- existence of the parking rotation: a minimiser of (5 N + 1) S(t) - N t on [0, 5 N]
theorem p211M3_exists (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (hc : (∑ i, c i) = N) :
    ∃ j : ℕ, j < 5 * N + 1 ∧
      ∀ u : ℕ, 1 ≤ u → u ≤ 5 * N → u + 5 * p211M3_S c j ≤ 5 * p211M3_S c (j + u) := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (5 * N + 1))
    (fun t : ℕ => ((5 * N + 1 : ℕ) : ℤ) * (p211M3_S c t : ℤ) - (N : ℤ) * (t : ℤ))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  rw [Finset.mem_range] at hj
  refine ⟨j, hj, ?_⟩
  intro u hu1 hu2
  have key : ((5 * N + 1 : ℕ) : ℤ) * (p211M3_S c j : ℤ) - (N : ℤ) * (j : ℤ) ≤
      ((5 * N + 1 : ℕ) : ℤ) * (p211M3_S c (j + u) : ℤ) - (N : ℤ) * ((j + u : ℕ) : ℤ) := by
    by_cases h : j + u < 5 * N + 1
    · exact hmin (j + u) (Finset.mem_range.2 h)
    · have h3 := hmin (j + u - (5 * N + 1)) (Finset.mem_range.2 (by omega))
      have h4 := p211M3_S_add c (j + u - (5 * N + 1))
      have e : 5 * N + 1 + (j + u - (5 * N + 1)) = j + u := by omega
      rw [e, hc] at h4
      have h5 : ((j + u - (5 * N + 1) : ℕ) : ℤ) = ((j + u : ℕ) : ℤ) - ((5 * N + 1 : ℕ) : ℤ) := by
        omega
      beta_reduce at h3
      rw [h4]
      rw [h5] at h3
      push_cast at h3 ⊢
      linarith
  by_contra hcon
  have hcon' : 5 * (p211M3_S c (j + u) : ℤ) + 1 ≤ (u : ℤ) + 5 * (p211M3_S c j : ℤ) := by
    have : 5 * p211M3_S c (j + u) + 1 ≤ u + 5 * p211M3_S c j := by omega
    exact_mod_cast this
  have hu2' : (u : ℤ) ≤ 5 * (N : ℤ) := by exact_mod_cast hu2
  have hN0 : (0 : ℤ) ≤ 5 * (N : ℤ) + 1 := by positivity
  have hp := mul_le_mul_of_nonneg_left hcon' hN0
  push_cast at key
  linarith [hp, key, hu2']

theorem p211M3_existsUnique (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (hc : (∑ i, c i) = N) :
    ∃ j : Fin (5 * N + 1), p211_good N (p211M3_rot j c) ∧
      ∀ j' : Fin (5 * N + 1), p211_good N (p211M3_rot j' c) → j' = j := by
  obtain ⟨j, hj, h⟩ := p211M3_exists N c hc
  refine ⟨⟨j, hj⟩, (p211M3_good_iff N c ⟨j, hj⟩).2 ⟨hc, h⟩, ?_⟩
  intro j' hj'
  have h' := ((p211M3_good_iff N c j').1 hj').2
  apply Fin.ext
  show (j' : ℕ) = j
  rcases Nat.lt_trichotomy (j' : ℕ) j with h3 | h3 | h3
  · exact (p211M3_uniq_lt N c hc (j' : ℕ) j h3 hj h' h).elim
  · exact h3
  · exact (p211M3_uniq_lt N c hc j (j' : ℕ) h3 j'.isLt h h').elim

-- L5 cycle lemma (Pollak) and the count of all vectors
theorem p211_cycle (N : ℕ) (hN : 1 ≤ N) (s t : Finset (Fin (5 * N + 1) → ℕ))
    (hs : ∀ c, c ∈ s ↔ p211_good N c) (ht : ∀ c, c ∈ t ↔ (∑ i, c i) = N) :
    (5 * N + 1) * ∑ c ∈ s, 2 ^ (Finset.univ.filter (fun i => c i ≠ 0)).card =
      ∑ c ∈ t, 2 ^ (Finset.univ.filter (fun i => c i ≠ 0)).card := by
  have _hN := hN
  show (5 * N + 1) * ∑ c ∈ s, p211M3_w c = ∑ c ∈ t, p211M3_w c
  have h1 : ∀ c ∈ t, p211M3_w c =
      ∑ j : Fin (5 * N + 1), if p211M3_rot j c ∈ s then p211M3_w (p211M3_rot j c) else 0 := by
    intro c hc
    obtain ⟨j0, hj0, huniq⟩ := p211M3_existsUnique N c ((ht c).1 hc)
    rw [Finset.sum_eq_single j0]
    · rw [if_pos ((hs _).2 hj0), p211M3_w_rot]
    · intro j _ hne
      rw [if_neg]
      intro h
      exact hne (huniq j ((hs _).1 h))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∀ j : Fin (5 * N + 1),
      ∑ c ∈ t, (if p211M3_rot j c ∈ s then p211M3_w (p211M3_rot j c) else 0) = ∑ c ∈ s, p211M3_w c := by
    intro j
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun c => p211M3_rot j c) (fun c => p211M3_rot (-j) c) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      exact (Finset.mem_filter.1 hc).2
    · intro c hc
      rw [Finset.mem_filter]
      constructor
      · rw [ht, p211M3_sum_rot]
        exact ((hs c).1 hc).1
      · rw [p211M3_rot_rot]
        exact hc
    · intro c _
      exact p211M3_rot_rot' j c
    · intro c _
      exact p211M3_rot_rot j c
    · intro c _
      rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun j _ => h2 j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

-- ===== module M3: count of all vectors =====
def p211M3_f (x : ℕ) : ℕ := if x ≠ 0 then 2 else 1

def p211M3_h : PowerSeries ℕ := PowerSeries.mk (fun _ : ℕ => (1 : ℕ))

theorem p211M3_w_prod {n : ℕ} (c : Fin (n + 1) → ℕ) : p211M3_w c = ∏ i, p211M3_f (c i) := by
  unfold p211M3_w p211M3_f
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem p211M3_hpow (d : ℕ) :
    p211M3_h ^ (d + 1) = PowerSeries.mk (fun n : ℕ => Nat.choose (d + n) d) := by
  unfold p211M3_h
  induction d with
  | zero =>
    ext n
    simp only [zero_add, pow_one, PowerSeries.coeff_mk, Nat.choose_zero_right]
  | succ d hd =>
    ext n
    rw [pow_add, hd, pow_one, mul_comm, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, one_mul]
    rw [Finset.sum_antidiagonal_choose_add, add_right_comm]

theorem p211M3_sum_coeff (m N : ℕ) (t : Finset (Fin m → ℕ)) (ht : ∀ c, c ∈ t ↔ (∑ i, c i) = N) :
    ∑ c ∈ t, ∏ i, p211M3_f (c i) = PowerSeries.coeff N ((PowerSeries.mk p211M3_f) ^ m) := by
  have h1 : (PowerSeries.mk p211M3_f) ^ m = ∏ _i : Fin m, PowerSeries.mk p211M3_f := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, PowerSeries.coeff_prod]
  symm
  refine Finset.sum_nbij' (fun l => (l : Fin m → ℕ)) (fun c => Finsupp.equivFunOnFinite.symm c)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    exact (ht _).2 hl.1
  · intro c hc
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(ht c).1 hc, Finset.subset_univ _⟩
  · intro l _
    exact Finsupp.equivFunOnFinite_symm_coe l
  · intro c _
    rfl
  · intro l _
    exact Finset.prod_congr rfl (fun i _ => PowerSeries.coeff_mk _ _)

theorem p211M3_g_eq : PowerSeries.mk p211M3_f =
    PowerSeries.C (2 : ℕ) * (PowerSeries.X * p211M3_h) + 1 := by
  unfold p211M3_h
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    rfl
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
    unfold p211M3_f
    rw [if_pos (Nat.succ_ne_zero n)]
    rfl

theorem p211M3_term (m N k : ℕ) :
    PowerSeries.coeff N ((PowerSeries.C (2 : ℕ) * (PowerSeries.X * p211M3_h)) ^ k * 1 ^ (m - k) *
        ((m.choose k : ℕ) : PowerSeries ℕ)) =
      2 ^ k * m.choose k * (if k ≤ N then PowerSeries.coeff (N - k) (p211M3_h ^ k) else 0) := by
  have hc : ((m.choose k : ℕ) : PowerSeries ℕ) = PowerSeries.C (m.choose k) := by
    rw [← map_natCast (PowerSeries.C : ℕ →+* PowerSeries ℕ), Nat.cast_id]
  have e : (PowerSeries.C (2 : ℕ) * (PowerSeries.X * p211M3_h)) ^ k * 1 ^ (m - k) *
        ((m.choose k : ℕ) : PowerSeries ℕ) =
      PowerSeries.C (2 ^ k * m.choose k) * (PowerSeries.X ^ k * p211M3_h ^ k) := by
    rw [hc, one_pow, mul_one, mul_pow, mul_pow, ← map_pow, map_mul]
    ring
  rw [e, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

theorem p211M3_coeff_pow (m N : ℕ) (hN : 1 ≤ N) :
    PowerSeries.coeff N ((PowerSeries.mk p211M3_f) ^ m) =
      ∑ k ∈ Finset.range m, m.choose (k + 1) * (N - 1).choose k * 2 ^ (k + 1) := by
  rw [p211M3_g_eq, _root_.add_pow, map_sum, Finset.sum_congr rfl (fun k _ => p211M3_term m N k),
    Finset.sum_range_succ']
  have h0 : PowerSeries.coeff (N - 0) (p211M3_h ^ 0) = 0 := by
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  rw [h0, ite_self, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [p211M3_hpow, PowerSeries.coeff_mk]
  by_cases hk : k + 1 ≤ N
  · rw [if_pos hk]
    have e : k + (N - (k + 1)) = N - 1 := by omega
    rw [e]
    ring
  · rw [if_neg hk, Nat.choose_eq_zero_of_lt (show N - 1 < k by omega), mul_zero, mul_zero, zero_mul]

theorem p211_all (N : ℕ) (hN : 1 ≤ N) (t : Finset (Fin (5 * N + 1) → ℕ))
    (ht : ∀ c, c ∈ t ↔ (∑ i, c i) = N) :
    ∑ c ∈ t, 2 ^ (Finset.univ.filter (fun i => c i ≠ 0)).card =
      ∑ k ∈ Finset.range N, (5 * N + 1).choose (k + 1) * (N - 1).choose k * 2 ^ (k + 1) := by
  have h1 : ∑ c ∈ t, 2 ^ (Finset.univ.filter (fun i => c i ≠ 0)).card =
      ∑ c ∈ t, ∏ i, p211M3_f (c i) := Finset.sum_congr rfl (fun c _ => p211M3_w_prod c)
  rw [h1, p211M3_sum_coeff (5 * N + 1) N t ht, p211M3_coeff_pow (5 * N + 1) N hN]
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (show N - 1 < k by omega), mul_zero, zero_mul]


-- ===== M4 =====

-- M4 (L6): the binomial identity, via G = (1 + X)^5 (X + 2) in Polynomial ℚ.
theorem p211M4_C2 : (Polynomial.C (2 : ℚ) : Polynomial ℚ) = 2 := map_ofNat Polynomial.C 2

-- inner sum = coefficient of x^n in G^i
theorem p211M4_inner (i n : ℕ) :
    ∑ j ∈ Finset.range (i + 1), ((i.choose j : ℚ) * ((5 * i + j).choose n : ℚ)) =
      (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ i).coeff n := by
  have h2 : (Polynomial.X + Polynomial.C 2 : Polynomial ℚ) = (1 + Polynomial.X) + 1 := by
    rw [p211M4_C2]; ring
  rw [mul_pow, ← pow_mul, h2, add_pow (1 + Polynomial.X : Polynomial ℚ) 1 i, Finset.mul_sum,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h3 : (1 + Polynomial.X : Polynomial ℚ) ^ (5 * i) *
      ((1 + Polynomial.X) ^ j * 1 ^ (i - j) * ((i.choose j : ℕ) : Polynomial ℚ)) =
      Polynomial.C ((i.choose j : ℕ) : ℚ) * (1 + Polynomial.X) ^ (5 * i + j) := by
    rw [Polynomial.C_eq_natCast, pow_add, one_pow]; ring
  rw [h3, Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]

-- (G - 2)^(n+1) is divisible by X^(n+1), so its coefficient of x^n vanishes
theorem p211M4_vanish (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1 + 1), ((-2 : ℚ) ^ (n + 1 - i) * ((n + 1).choose i : ℚ)) *
      (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ i).coeff n = 0 := by
  have hG : ((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) + Polynomial.C (-2) =
      Polynomial.X * (11 + 25 * Polynomial.X + 30 * Polynomial.X ^ 2 + 20 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 4 + Polynomial.X ^ 5) := by
    rw [Polynomial.C_neg, p211M4_C2]; ring
  have hp : ((((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) +
      Polynomial.C (-2)) ^ (n + 1)).coeff n = 0 := by
    rw [hG, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  rw [add_pow ((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2))
    (Polynomial.C (-2)) (n + 1), Polynomial.finsetSum_coeff] at hp
  rw [← hp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
  ring

-- coefficient of x^n in G^(n+1)
theorem p211M4_top (n : ℕ) :
    (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ (n + 1)).coeff n =
      ∑ k ∈ Finset.range (n + 1),
        ((5 * (n + 1)).choose k : ℚ) * (2 ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ)) := by
  rw [mul_pow, ← pow_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q => ((1 + Polynomial.X : Polynomial ℚ) ^ (5 * (n + 1))).coeff p *
        ((Polynomial.X + Polynomial.C 2 : Polynomial ℚ) ^ (n + 1)).coeff q) n]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e1 : n + 1 - (n - k) = k + 1 := by omega
  have e2 : (n + 1).choose (n - k) = (n + 1).choose (k + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [Polynomial.coeff_one_add_X_pow, Polynomial.coeff_X_add_C_pow, e1, e2]

-- termwise: C(5N+1,k+1) C(N-1,k) N = (5N+1) C(5N,k) C(N,k+1), N = n+1
theorem p211M4_term (n k : ℕ) :
    ((5 * (n + 1) + 1).choose (k + 1) : ℚ) * (n.choose k : ℚ) * ((n : ℚ) + 1) =
      (5 * ((n : ℚ) + 1) + 1) * (((5 * (n + 1)).choose k : ℚ) * ((n + 1).choose (k + 1) : ℚ)) := by
  have h1 : ((n : ℚ) + 1) * (n.choose k : ℚ) = ((n + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have h2 : (5 * ((n : ℚ) + 1) + 1) * ((5 * (n + 1)).choose k : ℚ) =
      ((5 * (n + 1) + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (5 * (n + 1)) k
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  refine mul_right_cancel₀ hk ?_
  linear_combination ((k : ℚ) + 1) * ((5 * (n + 1) + 1).choose (k + 1) : ℚ) * h1 -
    ((k : ℚ) + 1) * ((n + 1).choose (k + 1) : ℚ) * h2

-- L6 identity (interface lemma, statement exactly as in the P211 skeleton)
theorem p211_ident (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (((5 * (n + 1) + 1).choose (k + 1) : ℚ) * ((n + 1 - 1).choose k : ℚ) * 2 ^ (k + 1))) /
        (2 * (5 * (n + 1) + 1)) =
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
      (-2 : ℚ) ^ (n - i) * (i.choose j : ℚ) * ((5 * i + j).choose n : ℚ) *
        ((n + 1).choose i : ℚ) / (n + 1) := by
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hm : (2 * (5 * ((n : ℚ) + 1) + 1)) ≠ 0 := by positivity
  have hR : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
      (-2 : ℚ) ^ (n - i) * (i.choose j : ℚ) * ((5 * i + j).choose n : ℚ) *
        ((n + 1).choose i : ℚ) / (n + 1)) =
      (∑ i ∈ Finset.range (n + 1), ((-2 : ℚ) ^ (n - i) * ((n + 1).choose i : ℚ)) *
        (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ i).coeff n) /
        ((n : ℚ) + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← p211M4_inner i n, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hL : (∑ k ∈ Finset.range (n + 1),
      (((5 * (n + 1) + 1).choose (k + 1) : ℚ) * ((n + 1 - 1).choose k : ℚ) * 2 ^ (k + 1))) =
      ((5 * ((n : ℚ) + 1) + 1) *
        (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ (n + 1)).coeff n) /
        ((n : ℚ) + 1) := by
    rw [p211M4_top, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.add_sub_cancel, eq_div_iff hn]
    linear_combination (2 : ℚ) ^ (k + 1) * p211M4_term n k
  have hv := p211M4_vanish n
  rw [Finset.sum_range_succ] at hv
  have hS : (∑ i ∈ Finset.range (n + 1), ((-2 : ℚ) ^ (n + 1 - i) * ((n + 1).choose i : ℚ)) *
      (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ i).coeff n) =
      (-2 : ℚ) * ∑ i ∈ Finset.range (n + 1), ((-2 : ℚ) ^ (n - i) * ((n + 1).choose i : ℚ)) *
        (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ i).coeff n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have e : n + 1 - i = (n - i) + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [e, pow_succ]
    ring
  rw [hS, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul] at hv
  have hc : (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ (n + 1)).coeff n =
      2 * ∑ i ∈ Finset.range (n + 1), ((-2 : ℚ) ^ (n - i) * ((n + 1).choose i : ℚ)) *
        (((1 + Polynomial.X : Polynomial ℚ) ^ 5 * (Polynomial.X + Polynomial.C 2)) ^ i).coeff n := by
    linear_combination hv
  rw [hR, hL, div_div, div_eq_div_iff (mul_ne_zero hn hm) hn, hc]
  ring


-- ===== M5 =====


-- M5 part 1: canonical words

def p211_canon : List (ℕ × ℕ) → (ℕ → Bool) → List ℕ
  | [], _ => []
  | (z, m) :: r, f => if f z then List.replicate m z ++ p211_canon r f else p211_canon r f ++ List.replicate m z

def p211M5_L : ℕ → (ℕ → ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | K + 1, cnt => (K, cnt K) :: p211M5_L K cnt

def p211M5_cK (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) : List ℕ := p211_canon (p211M5_L K cnt) f

theorem p211M5_cK_zero (cnt : ℕ → ℕ) (f : ℕ → Bool) : p211M5_cK 0 cnt f = [] := rfl

theorem p211M5_cK_succ (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) :
    p211M5_cK (K + 1) cnt f =
      if f K then List.replicate (cnt K) K ++ p211M5_cK K cnt f
      else p211M5_cK K cnt f ++ List.replicate (cnt K) K := rfl

theorem p211M5_cK_count (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) (t : ℕ) :
    (p211M5_cK K cnt f).count t = if t < K then cnt t else 0 := by
  induction K with
  | zero =>
    rw [p211M5_cK_zero, List.count_nil, if_neg (Nat.not_lt_zero t)]
  | succ K ih =>
    have h1 : (List.replicate (cnt K) K).count t = if t = K then cnt K else 0 := by
      rw [List.count_replicate]
      by_cases h : t = K
      · subst h
        simp only [beq_self_eq_true, if_true]
      · have h' : ¬ K = t := fun e => h e.symm
        simp only [beq_iff_eq, h', h, if_false]
    have key : (p211M5_cK (K + 1) cnt f).count t =
        (List.replicate (cnt K) K).count t + (p211M5_cK K cnt f).count t := by
      rw [p211M5_cK_succ]
      split_ifs
      · rw [List.count_append]
      · rw [List.count_append, Nat.add_comm]
    rw [key, h1, ih]
    rcases Nat.lt_trichotomy t K with h | h | h
    · rw [if_neg (by omega), if_pos h, if_pos (by omega), Nat.zero_add]
    · subst h
      rw [if_pos rfl, if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), Nat.add_zero]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem p211M5_cK_mem (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) (t : ℕ) :
    t ∈ p211M5_cK K cnt f ↔ t < K ∧ cnt t ≠ 0 := by
  rw [← List.count_pos_iff, p211M5_cK_count]
  by_cases h : t < K
  · rw [if_pos h]
    constructor
    · intro h2
      exact ⟨h, by omega⟩
    · intro h2
      have := h2.2
      omega
  · rw [if_neg h]
    constructor
    · intro h2
      omega
    · intro h2
      exact absurd h2.1 h

theorem p211M5_cK_length (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) :
    (p211M5_cK K cnt f).length = ∑ t ∈ Finset.range K, cnt t := by
  induction K with
  | zero =>
    rw [p211M5_cK_zero, Finset.sum_range_zero, List.length_nil]
  | succ K ih =>
    rw [p211M5_cK_succ, Finset.sum_range_succ, ← ih]
    split_ifs
    · rw [List.length_append, List.length_replicate, Nat.add_comm]
    · rw [List.length_append, List.length_replicate]

theorem p211M5_cK_congr (K : ℕ) (cnt cnt' : ℕ → ℕ) (f f' : ℕ → Bool)
    (hc : ∀ t, t < K → cnt t = cnt' t) (hf : ∀ t, t < K → f t = f' t) :
    p211M5_cK K cnt f = p211M5_cK K cnt' f' := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have e1 := ih (fun t ht => hc t (by omega)) (fun t ht => hf t (by omega))
    have e2 := hc K (by omega)
    have e3 := hf K (by omega)
    rw [p211M5_cK_succ, p211M5_cK_succ, e1, e2, e3]

theorem p211M5_cK_nil (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) (h : ∀ t, t < K → cnt t = 0) :
    p211M5_cK K cnt f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  rw [p211M5_cK_mem] at ht
  exact ht.2 (h t ht.1)

theorem p211M5_cK_congr2 (K : ℕ) (cnt : ℕ → ℕ) (f g : ℕ → Bool)
    (h : ∀ v, v < K → cnt v ≠ 0 → (∃ u, u < v ∧ cnt u ≠ 0) → f v = g v) :
    p211M5_cK K cnt f = p211M5_cK K cnt g := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have ih' := ih (fun v hv => h v (by omega))
    rw [p211M5_cK_succ, p211M5_cK_succ, ih']
    by_cases h0 : cnt K = 0
    · rw [h0]
      simp only [List.replicate_zero, List.nil_append, List.append_nil, ite_self]
    · by_cases h1 : ∃ u, u < K ∧ cnt u ≠ 0
      · rw [h K (by omega) h0 h1]
      · have hn : p211M5_cK K cnt g = [] := by
          apply p211M5_cK_nil
          intro t ht
          by_contra h2
          exact h1 ⟨t, ht, h2⟩
        rw [hn]
        simp only [List.nil_append, List.append_nil, ite_self]

theorem p211M5_rep_sub (v u m z : ℕ) (h : List.Sublist [v, u] (List.replicate m z)) :
    v = z ∧ u = z := by
  have hv := List.eq_of_mem_replicate (h.subset (List.mem_cons.mpr (Or.inl rfl)))
  have hu := List.eq_of_mem_replicate
    (h.subset (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  exact ⟨hv, hu⟩

theorem p211M5_cK_sub (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) (u v : ℕ) (huv : u < v)
    (hvK : v < K) (hu : cnt u ≠ 0) (hv : cnt v ≠ 0) :
    List.Sublist [v, u] (p211M5_cK K cnt f) ↔ f v = true := by
  induction K with
  | zero => exact absurd hvK (Nat.not_lt_zero v)
  | succ K ih =>
    rw [p211M5_cK_succ]
    rcases Nat.lt_or_ge v K with h | h
    · have ih' := ih h
      by_cases hf : f K = true
      · rw [if_pos hf, p211M2_app, ih']
        constructor
        · rintro (h1 | ⟨h1, _⟩ | h1)
          · have h2 := p211M5_rep_sub _ _ _ _ h1
            omega
          · have h2 := List.eq_of_mem_replicate h1
            omega
          · exact h1
        · intro h1
          exact Or.inr (Or.inr h1)
      · rw [if_neg hf, p211M2_app, ih']
        constructor
        · rintro (h1 | ⟨_, h1⟩ | h1)
          · exact h1
          · have h2 := List.eq_of_mem_replicate h1
            omega
          · have h2 := p211M5_rep_sub _ _ _ _ h1
            omega
        · intro h1
          exact Or.inl h1
    · have hvK' : v = K := by omega
      subst hvK'
      by_cases hf : f v = true
      · rw [if_pos hf, p211M2_app]
        constructor
        · intro _
          exact hf
        · intro _
          refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · exact List.mem_replicate.mpr ⟨hv, rfl⟩
          · exact (p211M5_cK_mem _ _ _ _).mpr ⟨huv, hu⟩
      · rw [if_neg hf, p211M2_app]
        constructor
        · rintro (h1 | ⟨h1, _⟩ | h1)
          · have h2 := (p211M5_cK_mem _ _ _ _).mp (h1.subset (List.mem_cons.mpr (Or.inl rfl)))
            omega
          · have h2 := (p211M5_cK_mem _ _ _ _).mp h1
            omega
          · have h2 := p211M5_rep_sub _ _ _ _ h1
            omega
        · intro h1
          exact absurd h1 hf

-- M5 part 2: the invariant bit and the normal form

theorem p211M5_pred (P : ℕ → Prop) (v : ℕ) (h : ∃ u, u < v ∧ P u) :
    ∃ u, u < v ∧ P u ∧ ∀ t, P t → t ≤ u ∨ v ≤ t := by
  induction v with
  | zero =>
    obtain ⟨u, hu, _⟩ := h
    exact absurd hu (Nat.not_lt_zero u)
  | succ v ih =>
    by_cases hv : P v
    · exact ⟨v, Nat.lt_succ_self v, hv, fun t _ => by omega⟩
    · obtain ⟨u, hu, hPu⟩ := h
      have huv : u < v := by
        rcases Nat.lt_or_ge u v with h1 | h1
        · exact h1
        · have h2 : u = v := by omega
          rw [h2] at hPu
          exact absurd hPu hv
      obtain ⟨u', hu', hP', hgap⟩ := ih ⟨u, huv, hPu⟩
      refine ⟨u', by omega, hP', fun t ht => ?_⟩
      rcases hgap t ht with h1 | h1
      · exact Or.inl h1
      · by_cases h2 : t = v
        · rw [h2] at ht
          exact absurd ht hv
        · exact Or.inr (by omega)

def p211M5_bit (w : List ℕ) (v : ℕ) : Prop :=
  ∃ u, u ∈ w ∧ u < v ∧ (∀ t ∈ w, t ≤ u ∨ v ≤ t) ∧ List.Sublist [v, u] w

theorem p211M5_bit_mem {w : List ℕ} {v : ℕ} (h : p211M5_bit w v) : v ∈ w := by
  obtain ⟨u, _, _, _, hs⟩ := h
  exact hs.subset (List.mem_cons.mpr (Or.inl rfl))

theorem p211M5_bit_eqv {x y : List ℕ} (h : Relation.EqvGen HStep x y) (v : ℕ)
    (hb : p211M5_bit x v) : p211M5_bit y v := by
  obtain ⟨u, hu, huv, hgap, hs⟩ := hb
  exact ⟨u, (p211M2_mem_eqv h u).mp hu, huv, fun t ht => hgap t ((p211M2_mem_eqv h t).mpr ht),
    (p211M2_inv_eqv h huv hgap).mp hs⟩

theorem p211M5_bit_iff {x y : List ℕ} (h : Relation.EqvGen HStep x y) (v : ℕ) :
    p211M5_bit x v ↔ p211M5_bit y v :=
  ⟨p211M5_bit_eqv h v, p211M5_bit_eqv (Relation.EqvGen.symm _ _ h) v⟩

theorem p211M5_bit_cK (K : ℕ) (cnt : ℕ → ℕ) (f : ℕ → Bool) (v : ℕ) (hvK : v < K)
    (hv : cnt v ≠ 0) (hex : ∃ u, u < v ∧ cnt u ≠ 0) :
    p211M5_bit (p211M5_cK K cnt f) v ↔ f v = true := by
  constructor
  · rintro ⟨u, hu, huv, _, hs⟩
    rw [p211M5_cK_mem] at hu
    exact (p211M5_cK_sub K cnt f u v huv hvK hu.2 hv).mp hs
  · intro hf
    obtain ⟨u, huv, hu, hgap⟩ := p211M5_pred (fun t => cnt t ≠ 0) v hex
    refine ⟨u, (p211M5_cK_mem _ _ _ _).mpr ⟨by omega, hu⟩, huv, ?_,
      (p211M5_cK_sub K cnt f u v huv hvK hu hv).mpr hf⟩
    intro t ht
    exact hgap t ((p211M5_cK_mem _ _ _ _).mp ht).2

theorem p211M5_norm (K : ℕ) : ∀ w : List ℕ, (∀ t ∈ w, t < K) →
    ∃ f : ℕ → Bool, Relation.EqvGen HStep w (p211M5_cK K (fun t => w.count t) f) := by
  induction K with
  | zero =>
    intro w hw
    have hnil : w = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun t ht => absurd (hw t ht) (Nat.not_lt_zero t))
    subst hnil
    exact ⟨fun _ => true, Relation.EqvGen.refl _⟩
  | succ K ih =>
    intro w hw
    have hw' : ∀ t ∈ w.filter (fun t => t ≠ K), t < K := by
      intro t ht
      rw [List.mem_filter] at ht
      have h1 := hw t ht.1
      have h2 : t ≠ K := of_decide_eq_true ht.2
      omega
    obtain ⟨f', hf'⟩ := ih _ hw'
    have hcnt : ∀ t, t < K → (w.filter (fun t => t ≠ K)).count t = w.count t := by
      intro t ht
      exact List.count_filter (decide_eq_true (by omega))
    rcases p211_split w K (fun t ht => Nat.lt_succ_iff.mp (hw t ht)) with h | h
    · obtain ⟨g, hgK, hg⟩ : ∃ g : ℕ → Bool, g K = true ∧ ∀ t, t < K → f' t = g t :=
        ⟨fun t => if t = K then true else f' t, if_pos rfl,
          fun t ht => (if_neg (by omega)).symm⟩
      refine ⟨g, ?_⟩
      rw [p211M5_cK_succ, if_pos hgK]
      have h2 := p211_ctx (List.replicate (w.count K) K) [] hf'
      simp only [List.append_nil] at h2
      have e := p211M5_cK_congr K (fun t => (w.filter (fun t => t ≠ K)).count t)
        (fun t => w.count t) f' g hcnt hg
      rw [e] at h2
      exact Relation.EqvGen.trans _ _ _ h h2
    · obtain ⟨g, hgK, hg⟩ : ∃ g : ℕ → Bool, ¬ g K = true ∧ ∀ t, t < K → f' t = g t :=
        ⟨fun t => if t = K then false else f' t,
          fun e => Bool.false_ne_true ((if_pos rfl).symm.trans e),
          fun t ht => (if_neg (by omega)).symm⟩
      refine ⟨g, ?_⟩
      rw [p211M5_cK_succ, if_neg hgK]
      have h2 := p211_ctx [] (List.replicate (w.count K) K) hf'
      simp only [List.nil_append] at h2
      have e := p211M5_cK_congr K (fun t => (w.filter (fun t => t ≠ K)).count t)
        (fun t => w.count t) f' g hcnt hg
      rw [e] at h2
      exact Relation.EqvGen.trans _ _ _ h h2

theorem p211M5_inj (K : ℕ) (x y : List ℕ) (hx : ∀ t ∈ x, t < K)
    (hc : ∀ t, x.count t = y.count t) (hb : ∀ v, p211M5_bit x v ↔ p211M5_bit y v) :
    Relation.EqvGen HStep x y := by
  have hy : ∀ t ∈ y, t < K := by
    intro t ht
    apply hx
    rw [← List.count_pos_iff] at ht ⊢
    rw [hc]
    exact ht
  obtain ⟨f, hf⟩ := p211M5_norm K x hx
  obtain ⟨g, hg⟩ := p211M5_norm K y hy
  have e1 : (fun t => x.count t) = (fun t => y.count t) := funext hc
  rw [e1] at hf
  have e2 : p211M5_cK K (fun t => y.count t) f = p211M5_cK K (fun t => y.count t) g := by
    apply p211M5_cK_congr2
    intro v hvK hv hex
    have i1 := p211M5_bit_cK K (fun t => y.count t) f v hvK hv hex
    have i2 := p211M5_bit_cK K (fun t => y.count t) g v hvK hv hex
    have i3 : p211M5_bit (p211M5_cK K (fun t => y.count t) f) v ↔
        p211M5_bit (p211M5_cK K (fun t => y.count t) g) v :=
      (p211M5_bit_iff hf v).symm.trans ((hb v).trans (p211M5_bit_iff hg v))
    exact Bool.eq_iff_iff.mpr (i1.symm.trans (i3.trans i2))
  rw [e2] at hf
  exact Relation.EqvGen.trans _ _ _ hf (Relation.EqvGen.symm _ _ hg)

-- M5 part 3: sums of counts, parking words and count vectors

theorem p211M5_filter_len (w : List ℕ) (B : ℕ) :
    (w.filter (fun x => x ≤ B)).length = ∑ t ∈ Finset.range (B + 1), w.count t := by
  induction w with
  | nil =>
    simp only [List.filter_nil, List.length_nil, List.count_nil, Finset.sum_const_zero]
  | cons a w ih =>
    have hs : ∑ t ∈ Finset.range (B + 1), (a :: w).count t =
        (∑ t ∈ Finset.range (B + 1), w.count t) + if a ≤ B then 1 else 0 := by
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_range, Nat.lt_succ_iff]
    by_cases h : a ≤ B
    · rw [List.filter_cons_of_pos (p := fun x => decide (x ≤ B)) (decide_eq_true h),
        List.length_cons, ih, hs, if_pos h]
    · rw [List.filter_cons_of_neg (p := fun x => decide (x ≤ B))
        (fun e => h (of_decide_eq_true e)), ih, hs, if_neg h]
      exact (Nat.add_zero _).symm

theorem p211M5_fin_sum (M : ℕ) (g : ℕ → ℕ) :
    ∑ i : Fin M, g (i : ℕ) = ∑ t ∈ Finset.range M, g t :=
  Fin.sum_univ_eq_sum_range g M

theorem p211M5_fin_sum_le (M : ℕ) (g : ℕ → ℕ) (v : Fin M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin M => i ≤ v), g (i : ℕ) =
      ∑ t ∈ Finset.range ((v : ℕ) + 1), g t := by
  rw [Finset.sum_filter]
  have h1 : ∑ i : Fin M, (if i ≤ v then g (i : ℕ) else 0) =
      ∑ i : Fin M, (fun t : ℕ => if t ≤ (v : ℕ) then g t else 0) (i : ℕ) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ≤ v
    · rw [if_pos h]
      exact (if_pos (Fin.le_def.mp h)).symm
    · rw [if_neg h]
      exact (if_neg (fun h' => h (Fin.le_def.mpr h'))).symm
  rw [h1, Fin.sum_univ_eq_sum_range (fun t : ℕ => if t ≤ (v : ℕ) then g t else 0) M,
    ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  have hv := v.isLt
  omega

theorem p211M5_park_bound (N : ℕ) (hN : 1 ≤ N) (w : List ℕ) (hl : w.length = N)
    (hp : IsParking w) : ∀ t ∈ w, 1 ≤ t ∧ t < 5 * N + 1 + 1 := by
  intro t ht
  refine ⟨hp.1 t ht, ?_⟩
  have h1 := hp.2 N hN (le_of_eq hl.symm)
  have h2 : w.filter (fun x => x ≤ 5 * (N - 1) + 1) = w :=
    (List.filter_sublist (l := w)).eq_of_length_le (by omega)
  have h3 := List.filter_eq_self.mp h2 t ht
  have h4 : t ≤ 5 * (N - 1) + 1 := of_decide_eq_true h3
  omega

theorem p211M5_good_of_park (N : ℕ) (hN : 1 ≤ N) (w : List ℕ) (hl : w.length = N)
    (hp : IsParking w) : p211_good N (fun i => w.count ((i : ℕ) + 1)) := by
  have hb := p211M5_park_bound N hN w hl hp
  have h0 : w.count 0 = 0 := List.count_eq_zero.mpr (fun h => by
    have h' := (hb 0 h).1
    omega)
  have hsum : ∀ B, ∑ t ∈ Finset.range B, w.count (t + 1) =
      (w.filter (fun x => x ≤ B)).length := by
    intro B
    rw [p211M5_filter_len, Finset.sum_range_succ', h0, Nat.add_zero]
  unfold p211_good
  refine ⟨?_, ?_⟩
  · rw [p211M5_fin_sum (5 * N + 1) (fun t => w.count (t + 1)), hsum]
    have h2 : w.filter (fun x => x ≤ 5 * N + 1) = w := by
      apply List.filter_eq_self.mpr
      intro t ht
      exact decide_eq_true (by
        have h' := (hb t ht).2
        omega)
    rw [h2, hl]
  · intro v hv
    rw [p211M5_fin_sum_le (5 * N + 1) (fun t => w.count (t + 1)) v, hsum]
    have hk := hp.2 ((v : ℕ) / 5 + 1) (by omega) (by rw [hl]; omega)
    have hmono : (w.filter (fun x => x ≤ 5 * ((v : ℕ) / 5 + 1 - 1) + 1)).length ≤
        (w.filter (fun x => x ≤ (v : ℕ) + 1)).length := by
      rw [p211M5_filter_len, p211M5_filter_len]
      apply Finset.sum_le_sum_of_subset
      intro t ht
      rw [Finset.mem_range] at ht ⊢
      omega
    omega

-- M5 part 4: the target of the bijection

def p211M5_sm (N : ℕ) (c : Fin (5 * N + 1) → ℕ) : Finset (Fin (5 * N + 1)) :=
  Finset.univ.filter (fun i => c i ≠ 0 ∧ ∃ j, j < i ∧ c j ≠ 0)

theorem p211M5_sm_card (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (hne : ∃ i, c i ≠ 0) :
    (Finset.univ.filter (fun i => c i ≠ 0)).card = (p211M5_sm N c).card + 1 := by
  have hne' : (Finset.univ.filter (fun i => c i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, c m ≠ 0 ∧ ∀ j, c j ≠ 0 → m ≤ j := by
    refine ⟨(Finset.univ.filter (fun i => c i ≠ 0)).min' hne', ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
    · intro j hj
      exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have e : Finset.univ.filter (fun i => c i ≠ 0) = insert m (p211M5_sm N c) := by
    ext i
    simp only [p211M5_sm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases h : i = m
      · exact Or.inl h
      · exact Or.inr ⟨hi, m, lt_of_le_of_ne (hmin i hi) (fun e => h e.symm), hm⟩
    · rintro (h | h)
      · rw [h]
        exact hm
      · exact h.1
  have hnot : m ∉ p211M5_sm N c := by
    intro h
    obtain ⟨_, j, hj, hcj⟩ := (Finset.mem_filter.mp h).2
    exact absurd (hmin j hcj) (not_le.mpr hj)
  rw [e, Finset.card_insert_of_notMem hnot]

noncomputable def p211M5_D (N : ℕ) (w : List ℕ) : Finset (Fin (5 * N + 1)) :=
  @Finset.filter _ (fun i => p211M5_bit w ((i : ℕ) + 1)) (fun _ => Classical.propDecidable _)
    Finset.univ

theorem p211M5_D_mem (N : ℕ) (w : List ℕ) (i : Fin (5 * N + 1)) :
    i ∈ p211M5_D N w ↔ p211M5_bit w ((i : ℕ) + 1) := by
  unfold p211M5_D
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans
    (and_iff_right (Finset.mem_univ i))

noncomputable def p211M5_Phi (N : ℕ) (w : List ℕ) :
    (Σ _ : Fin (5 * N + 1) → ℕ, Finset (Fin (5 * N + 1))) :=
  ⟨fun i => w.count ((i : ℕ) + 1), p211M5_D N w⟩

def p211M5_T (N : ℕ) (s : Finset (Fin (5 * N + 1) → ℕ)) :
    Finset (Σ _ : Fin (5 * N + 1) → ℕ, Finset (Fin (5 * N + 1))) :=
  s.sigma (fun c => (p211M5_sm N c).powerset)

theorem p211M5_D_sub (N : ℕ) (w : List ℕ) (hpos : ∀ t ∈ w, 1 ≤ t) :
    p211M5_D N w ⊆ p211M5_sm N (fun i => w.count ((i : ℕ) + 1)) := by
  intro i hi
  rw [p211M5_D_mem] at hi
  have hv : (i : ℕ) + 1 ∈ w := p211M5_bit_mem hi
  obtain ⟨u, hu, huv, _, _⟩ := hi
  have hu1 := hpos u hu
  have hi' := i.isLt
  unfold p211M5_sm
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ i, ?_, ⟨u - 1, by omega⟩, ?_, ?_⟩
  · exact Nat.ne_of_gt (List.count_pos_iff.mpr hv)
  · rw [Fin.lt_def]
    show u - 1 < (i : ℕ)
    omega
  · show w.count (u - 1 + 1) ≠ 0
    rw [Nat.sub_add_cancel hu1]
    exact Nat.ne_of_gt (List.count_pos_iff.mpr hu)

theorem p211M5_Phi_mem (N : ℕ) (hN : 1 ≤ N) (s : Finset (Fin (5 * N + 1) → ℕ))
    (hs : ∀ c, c ∈ s ↔ p211_good N c) (w : List ℕ) (hl : w.length = N) (hp : IsParking w) :
    p211M5_Phi N w ∈ p211M5_T N s := by
  unfold p211M5_T p211M5_Phi
  rw [Finset.mem_sigma]
  refine ⟨(hs _).mpr (p211M5_good_of_park N hN w hl hp), ?_⟩
  rw [Finset.mem_powerset]
  exact p211M5_D_sub N w hp.1

theorem p211M5_Phi_eqv (N : ℕ) (x y : List ℕ) (h : Relation.EqvGen HStep x y) :
    p211M5_Phi N x = p211M5_Phi N y := by
  unfold p211M5_Phi
  have h1 : (fun i : Fin (5 * N + 1) => x.count ((i : ℕ) + 1)) =
      (fun i : Fin (5 * N + 1) => y.count ((i : ℕ) + 1)) :=
    funext (fun i => (p211_perm h).count_eq _)
  have h2 : p211M5_D N x = p211M5_D N y := by
    ext i
    rw [p211M5_D_mem, p211M5_D_mem]
    exact p211M5_bit_iff h _
  rw [h1, h2]

theorem p211M5_Phi_inj (N : ℕ) (hN : 1 ≤ N) (x y : List ℕ) (hlx : x.length = N)
    (hpx : IsParking x) (hly : y.length = N) (hpy : IsParking y)
    (h : p211M5_Phi N x = p211M5_Phi N y) : Relation.EqvGen HStep x y := by
  have hbx := p211M5_park_bound N hN x hlx hpx
  have hby := p211M5_park_bound N hN y hly hpy
  unfold p211M5_Phi at h
  have h1 : (fun i : Fin (5 * N + 1) => x.count ((i : ℕ) + 1)) =
      (fun i : Fin (5 * N + 1) => y.count ((i : ℕ) + 1)) := congrArg Sigma.fst h
  have h2 : p211M5_D N x = p211M5_D N y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  apply p211M5_inj (5 * N + 1 + 1) x y (fun t ht => (hbx t ht).2)
  · intro t
    by_cases ht : 1 ≤ t ∧ t < 5 * N + 1 + 1
    · have h3 : x.count (t - 1 + 1) = y.count (t - 1 + 1) :=
        congrFun h1 ⟨t - 1, by omega⟩
      have e : t - 1 + 1 = t := by omega
      rw [e] at h3
      exact h3
    · have hx0 : x.count t = 0 := List.count_eq_zero.mpr (fun hm => ht (hbx t hm))
      have hy0 : y.count t = 0 := List.count_eq_zero.mpr (fun hm => ht (hby t hm))
      rw [hx0, hy0]
  · intro v
    by_cases hv : 1 ≤ v ∧ v < 5 * N + 1 + 1
    · have h4 : p211M5_bit x (v - 1 + 1) ↔ p211M5_bit y (v - 1 + 1) := by
        have h5 := Finset.ext_iff.mp h2 ⟨v - 1, by omega⟩
        rw [p211M5_D_mem, p211M5_D_mem] at h5
        exact h5
      have e : v - 1 + 1 = v := by omega
      rw [e] at h4
      exact h4
    · constructor
      · intro hb
        exact absurd (hbx v (p211M5_bit_mem hb)) hv
      · intro hb
        exact absurd (hby v (p211M5_bit_mem hb)) hv

-- M5 part 5: surjectivity (the canonical word of a good vector and a subset)

theorem p211M5_ext (M : ℕ) (c : Fin M → ℕ) :
    ∃ cnt : ℕ → ℕ, cnt 0 = 0 ∧ ∀ i : Fin M, cnt ((i : ℕ) + 1) = c i := by
  refine ⟨fun t => if h : t - 1 < M then (if t = 0 then 0 else c ⟨t - 1, h⟩) else 0, ?_, ?_⟩
  · show (if h : 0 - 1 < M then (if (0 : ℕ) = 0 then 0 else c ⟨0 - 1, h⟩) else 0) = 0
    by_cases h : 0 - 1 < M
    · rw [dif_pos h, if_pos rfl]
    · rw [dif_neg h]
  · intro i
    have h : (i : ℕ) + 1 - 1 < M := by
      have h' := i.isLt
      omega
    show (if h : (i : ℕ) + 1 - 1 < M then
      (if (i : ℕ) + 1 = 0 then 0 else c ⟨(i : ℕ) + 1 - 1, h⟩) else 0) = c i
    rw [dif_pos h, if_neg (Nat.succ_ne_zero _)]
    exact congrArg c (Fin.ext (Nat.add_sub_cancel _ _))

theorem p211M5_extf (M : ℕ) (D : Finset (Fin M)) :
    ∃ f : ℕ → Bool, ∀ i : Fin M, f ((i : ℕ) + 1) = true ↔ i ∈ D := by
  classical
  refine ⟨fun v => decide (∃ j : Fin M, j ∈ D ∧ (j : ℕ) + 1 = v), ?_⟩
  intro i
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, e⟩
    have e' : j = i := Fin.ext (by omega)
    rw [← e']
    exact hj
  · intro h
    exact ⟨i, h, rfl⟩

theorem p211M5_surj_len (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (hc : p211_good N c)
    (cnt : ℕ → ℕ) (h0 : cnt 0 = 0) (h1 : ∀ i : Fin (5 * N + 1), cnt ((i : ℕ) + 1) = c i)
    (f : ℕ → Bool) : (p211M5_cK (5 * N + 1 + 1) cnt f).length = N := by
  rw [p211M5_cK_length, Finset.sum_range_succ', h0, Nat.add_zero,
    ← p211M5_fin_sum (5 * N + 1) (fun t => cnt (t + 1))]
  simp only [h1]
  exact hc.1

theorem p211M5_surj_park (N : ℕ) (c : Fin (5 * N + 1) → ℕ) (hc : p211_good N c)
    (cnt : ℕ → ℕ) (h0 : cnt 0 = 0) (h1 : ∀ i : Fin (5 * N + 1), cnt ((i : ℕ) + 1) = c i)
    (f : ℕ → Bool) : IsParking (p211M5_cK (5 * N + 1 + 1) cnt f) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [p211M5_cK_mem] at hx
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at hx
      exact absurd h0 hx.2
    · exact h
  · intro k hk1 hk2
    rw [p211M5_surj_len N c hc cnt h0 h1 f] at hk2
    have hlt : 5 * (k - 1) < 5 * N + 1 := by omega
    have hlt' : 5 * (k - 1) < 5 * N := by omega
    have e2 : ∑ t ∈ Finset.range (5 * (k - 1) + 1 + 1),
        (p211M5_cK (5 * N + 1 + 1) cnt f).count t =
        ∑ t ∈ Finset.range (5 * (k - 1) + 1 + 1), cnt t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [p211M5_cK_count, if_pos (by omega)]
    have hv : ∑ i ∈ Finset.univ.filter (fun i : Fin (5 * N + 1) => i ≤ ⟨5 * (k - 1), hlt⟩),
        cnt ((i : ℕ) + 1) = ∑ t ∈ Finset.range (5 * (k - 1) + 1), cnt (t + 1) :=
      p211M5_fin_sum_le (5 * N + 1) (fun t => cnt (t + 1)) ⟨5 * (k - 1), hlt⟩
    have e5 : ∑ i ∈ Finset.univ.filter (fun i : Fin (5 * N + 1) => i ≤ ⟨5 * (k - 1), hlt⟩),
        cnt ((i : ℕ) + 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (5 * N + 1) => i ≤ ⟨5 * (k - 1), hlt⟩), c i :=
      Finset.sum_congr rfl (fun i _ => h1 i)
    have hg : 5 * (k - 1) + 1 ≤
        5 * ∑ i ∈ Finset.univ.filter (fun i : Fin (5 * N + 1) => i ≤ ⟨5 * (k - 1), hlt⟩), c i :=
      hc.2 ⟨5 * (k - 1), hlt⟩ hlt'
    rw [p211M5_filter_len, e2, Finset.sum_range_succ', h0, Nat.add_zero, ← hv, e5]
    omega

theorem p211M5_surj_Phi (N : ℕ) (c : Fin (5 * N + 1) → ℕ)
    (D : Finset (Fin (5 * N + 1))) (hD : D ⊆ p211M5_sm N c)
    (cnt : ℕ → ℕ) (h1 : ∀ i : Fin (5 * N + 1), cnt ((i : ℕ) + 1) = c i)
    (f : ℕ → Bool) (hf : ∀ i : Fin (5 * N + 1), f ((i : ℕ) + 1) = true ↔ i ∈ D) :
    p211M5_Phi N (p211M5_cK (5 * N + 1 + 1) cnt f) = ⟨c, D⟩ := by
  unfold p211M5_Phi
  have e1 : (fun i : Fin (5 * N + 1) => (p211M5_cK (5 * N + 1 + 1) cnt f).count ((i : ℕ) + 1)) = c := by
    funext i
    have hi := i.isLt
    rw [p211M5_cK_count, if_pos (by omega), h1]
  have e2 : p211M5_D N (p211M5_cK (5 * N + 1 + 1) cnt f) = D := by
    ext i
    have hi := i.isLt
    rw [p211M5_D_mem]
    constructor
    · intro hb
      have hvm := (p211M5_cK_mem _ _ _ _).mp (p211M5_bit_mem hb)
      obtain ⟨u, hu, huv, _, hsub⟩ := hb
      rw [p211M5_cK_mem] at hu
      exact (hf i).mp ((p211M5_cK_sub _ cnt f u _ huv hvm.1 hu.2 hvm.2).mp hsub)
    · intro hiD
      have hm := hD hiD
      unfold p211M5_sm at hm
      rw [Finset.mem_filter] at hm
      obtain ⟨_, hci, j, hj, hcj⟩ := hm
      rw [Fin.lt_def] at hj
      refine (p211M5_bit_cK _ cnt f _ (by omega) ?_ ⟨(j : ℕ) + 1, by omega, ?_⟩).mpr
        ((hf i).mpr hiD)
      · rw [h1]
        exact hci
      · rw [h1]
        exact hcj
  rw [e1, e2]

-- M5 part 6: the bijection and the count

noncomputable def p211M5_F (N : ℕ) (s : Finset (Fin (5 * N + 1) → ℕ))
    (hmem : ∀ w : PF N, p211M5_Phi N w.1 ∈ p211M5_T N s) :
    Quot (Hypo N) → {x // x ∈ p211M5_T N s} :=
  Quot.lift (fun w : PF N => (⟨p211M5_Phi N w.1, hmem w⟩ : {x // x ∈ p211M5_T N s}))
    (fun x y h => Subtype.ext (p211M5_Phi_eqv N x.1 y.1 h))

theorem p211M5_F_inj (N : ℕ) (hN : 1 ≤ N) (s : Finset (Fin (5 * N + 1) → ℕ))
    (hmem : ∀ w : PF N, p211M5_Phi N w.1 ∈ p211M5_T N s) :
    Function.Injective (p211M5_F N s hmem) := by
  intro q1 q2
  induction q1 using Quot.ind with
  | mk x =>
    induction q2 using Quot.ind with
    | mk y =>
      intro h
      apply Quot.sound
      have h' : p211M5_Phi N x.1 = p211M5_Phi N y.1 := congrArg Subtype.val h
      exact p211M5_Phi_inj N hN x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2 h'

theorem p211M5_F_surj (N : ℕ) (s : Finset (Fin (5 * N + 1) → ℕ))
    (hs : ∀ c, c ∈ s ↔ p211_good N c)
    (hmem : ∀ w : PF N, p211M5_Phi N w.1 ∈ p211M5_T N s) :
    Function.Surjective (p211M5_F N s hmem) := by
  rintro ⟨⟨c, D⟩, hT⟩
  have hT' := hT
  unfold p211M5_T at hT'
  rw [Finset.mem_sigma, Finset.mem_powerset] at hT'
  have hc : p211_good N c := (hs c).mp hT'.1
  have hD : D ⊆ p211M5_sm N c := hT'.2
  obtain ⟨cnt, h0, h1⟩ := p211M5_ext (5 * N + 1) c
  obtain ⟨f, hf⟩ := p211M5_extf (5 * N + 1) D
  refine ⟨Quot.mk _ ⟨p211M5_cK (5 * N + 1 + 1) cnt f,
    p211M5_surj_len N c hc cnt h0 h1 f, p211M5_surj_park N c hc cnt h0 h1 f⟩, ?_⟩
  exact Subtype.ext (p211M5_surj_Phi N c D hD cnt h1 f hf)

theorem p211M5_card (N : ℕ) (hN : 1 ≤ N) (s : Finset (Fin (5 * N + 1) → ℕ))
    (hs : ∀ c, c ∈ s ↔ p211_good N c) : a N = (p211M5_T N s).card := by
  have hmem : ∀ w : PF N, p211M5_Phi N w.1 ∈ p211M5_T N s :=
    fun w => p211M5_Phi_mem N hN s hs w.1 w.2.1 w.2.2
  unfold a
  rw [Nat.card_eq_of_bijective (p211M5_F N s hmem)
    ⟨p211M5_F_inj N hN s hmem, p211M5_F_surj N s hs hmem⟩, Nat.card_eq_fintype_card,
    Fintype.card_coe]

theorem p211M5_goodset (N : ℕ) :
    ∃ s : Finset (Fin (5 * N + 1) → ℕ), ∀ c, c ∈ s ↔ p211_good N c := by
  classical
  refine ⟨(Fintype.piFinset (fun _ : Fin (5 * N + 1) => Finset.range (N + 1))).filter
    (fun c => p211_good N c), ?_⟩
  intro c
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range]
    have h1 : c i ≤ ∑ j, c j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
    have h2 : (∑ j, c j) = N := h.1
    omega

theorem p211M5_sumset (N : ℕ) :
    ∃ t : Finset (Fin (5 * N + 1) → ℕ), ∀ c, c ∈ t ↔ (∑ i, c i) = N := by
  refine ⟨(Fintype.piFinset (fun _ : Fin (5 * N + 1) => Finset.range (N + 1))).filter
    (fun c => (∑ i, c i) = N), ?_⟩
  intro c
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range]
    have h1 : c i ≤ ∑ j, c j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
    omega

theorem p211_classes (N : ℕ) (hN : 1 ≤ N) :
    ∃ s : Finset (Fin (5 * N + 1) → ℕ), (∀ c, c ∈ s ↔ p211_good N c) ∧
      2 * a N = ∑ c ∈ s, 2 ^ (Finset.univ.filter (fun i => c i ≠ 0)).card := by
  obtain ⟨s, hs⟩ := p211M5_goodset N
  refine ⟨s, hs, ?_⟩
  rw [p211M5_card N hN s hs]
  unfold p211M5_T
  rw [Finset.card_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hg : p211_good N c := (hs c).mp hc
  have hsum : (∑ i, c i) = N := hg.1
  have hne : ∃ i, c i ≠ 0 := by
    by_contra hcon
    have hz : (∑ i, c i) = 0 := Finset.sum_eq_zero (fun i _ => by
      by_contra h
      exact hcon ⟨i, h⟩)
    omega
  rw [Finset.card_powerset, p211M5_sm_card N c hne, pow_succ, Nat.mul_comm]

end OeisA243677Corrected

open OMA.S_oeis_a243677 OeisA243677Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a243677.main := by
  intro n
  obtain ⟨s, hs, h2⟩ := p211_classes (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  obtain ⟨t, ht⟩ := p211M5_sumset (n + 1)
  have h3 := p211_cycle (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) s t hs ht
  have h4 := p211_all (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) t ht
  rw [← h2, h4] at h3
  have h5 : ((5 * (n + 1) + 1 : ℕ) : ℚ) * (2 * (a (n + 1) : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), (((5 * (n + 1) + 1).choose (k + 1) : ℚ) *
        ((n + 1 - 1).choose k : ℚ) * 2 ^ (k + 1)) := by
    have h6 := congrArg (Nat.cast : ℕ → ℚ) h3
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at h6
    exact h6
  have hpos : (2 * (5 * ((n : ℚ) + 1) + 1)) ≠ 0 := by positivity
  rw [← p211_ident n, ← h5, eq_div_iff hpos]
  push_cast
  ring
