import OMAStatements.S_mo_395984

import Mathlib

/-!
# MathOverflow 395984: the factorisation identity and the kernel as a probability distribution

First conjunct: recursion over the cylinder; for a node the induction hypothesis gives joint c / mass (mark c) for
every child and the product collapses. Only mass q b ≠ 0 is used.
Second conjunct: nonnegativity from 0 ≤ p n and 0 < q < 1. Lists of length n are the tuples Fin n → Bool, and
Σ_v Π_i mass q (v i) = 1. Type false: only the all-false tuple contributes, fibre sum p n qⁿ / q, and
Σ_n p n qⁿ / q = q / q = 1 by the fixed-point equation. Type true: kernel_true·(1 − q) + kernel_false·q =
p n · Π mass, so the fibre sum is (p n − p n qⁿ)/(1 − q), and Σ_n gives (1 − q)/(1 − q) = 1 by `HasSum p 1` and the
fixed-point equation. Summability over all lists follows from nonnegativity.
-/

namespace Mo395984Corrected
open OMA.S_mo_395984

theorem p288_mass_false (q : ℝ) : mass q false = q := rfl

theorem p288_mass_true (q : ℝ) : mass q true = 1 - q := rfl

theorem p288_mass_pos (q : ℝ) (hq : 0 < q) (h1 : q < 1) (b : Bool) : 0 < mass q b := by
  cases b
  · rw [p288_mass_false]
    exact hq
  · rw [p288_mass_true]
    linarith

theorem p288_mark_fringe (a : Bool) : mark (Cylinder.fringe a) = a := by
  rw [mark]

theorem p288_mark_node (cs : List Cylinder) :
    mark (Cylinder.node cs) = (cs.map mark).any id := by
  rw [mark]

theorem p288_joint_fringe (p : ℕ → ℝ) (q : ℝ) (a : Bool) :
    joint p q (Cylinder.fringe a) = mass q a := by
  rw [joint]

theorem p288_joint_node (p : ℕ → ℝ) (q : ℝ) (cs : List Cylinder) :
    joint p q (Cylinder.node cs) = p cs.length * (cs.map (joint p q)).prod := by
  rw [joint]

theorem p288_branching_fringe (p : ℕ → ℝ) (q : ℝ) (b a : Bool) :
    branching p q b (Cylinder.fringe a) = if a = b then 1 else 0 := by
  rw [branching]

theorem p288_branching_node (p : ℕ → ℝ) (q : ℝ) (b : Bool) (cs : List Cylinder) :
    branching p q b (Cylinder.node cs)
      = kernel p q b (cs.map mark) * (cs.map (fun c => branching p q (mark c) c)).prod := by
  rw [branching]

theorem p288_prod_div {α : Type} (m : α → ℝ) (hm : ∀ a, m a ≠ 0) (g : α → ℝ) :
    ∀ l : List α, (l.map m).prod * (l.map (fun c => g c / m c)).prod = (l.map g).prod
  | [] => by
    simp only [List.map_nil, List.prod_nil, mul_one]
  | c :: l => by
    have ih := p288_prod_div m hm g l
    have hc := hm c
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]
    field_simp

theorem p288_factor (p : ℕ → ℝ) (q : ℝ) (hm : ∀ b, mass q b ≠ 0) :
    ∀ (t : Cylinder) (b : Bool),
      branching p q b t = (if mark t = b then joint p q t else 0) / mass q b
  | Cylinder.fringe a, b => by
    rw [p288_branching_fringe, p288_mark_fringe, p288_joint_fringe]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_pos rfl, div_self (hm a)]
    · rw [if_neg h, if_neg h, zero_div]
  | Cylinder.node cs, b => by
    have ih : ∀ c ∈ cs, branching p q (mark c) c = joint p q c / mass q (mark c) := by
      intro c hc
      have h := p288_factor p q hm c (mark c)
      rw [if_pos rfl] at h
      exact h
    have hmap : cs.map (fun c => branching p q (mark c) c)
        = cs.map (fun c => joint p q c / mass q (mark c)) :=
      List.map_congr_left ih
    rw [p288_branching_node, p288_mark_node, p288_joint_node, hmap, kernel]
    by_cases h : (List.map mark cs).any id = b
    · rw [if_pos h, if_pos h, List.length_map, List.map_map,
        ← p288_prod_div (fun c => mass q (mark c)) (fun c => hm (mark c)) (joint p q) cs]
      have hb := hm b
      simp only [Function.comp_def]
      field_simp
    · rw [if_neg h, if_neg h, zero_mul, zero_div]
termination_by t => sizeOf t

theorem p288_nonneg (p : ℕ → ℝ) (q : ℝ) (hp : ∀ n, 0 ≤ p n) (hm : ∀ b, 0 < mass q b)
    (b : Bool) (bs : List Bool) : 0 ≤ kernel p q b bs := by
  rw [kernel]
  by_cases h : bs.any id = b
  · rw [if_pos h]
    refine div_nonneg (mul_nonneg (hp _) (List.prod_nonneg ?_)) (hm b).le
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact (hm y).le
  · rw [if_neg h]

theorem p288_hasSum_list (f : List Bool → ℝ) (hf : ∀ bs, 0 ≤ f bs) (g : ℕ → ℝ) (a : ℝ)
    (hfib : ∀ n, ∑ v : Fin n → Bool, f (List.ofFn v) = g n) (hg : HasSum g a) :
    HasSum f a := by
  rw [← (List.equivSigmaTuple (α := Bool)).symm.hasSum_iff]
  have hfibS : ∀ n, HasSum
      (fun v : Fin n → Bool => (f ∘ ⇑(List.equivSigmaTuple (α := Bool)).symm) ⟨n, v⟩) (g n) := by
    intro n
    have h := hasSum_fintype (fun v : Fin n → Bool => f (List.ofFn v))
    rw [hfib n] at h
    exact h
  refine HasSum.sigma_of_hasSum hg hfibS ?_
  refine (summable_sigma_of_nonneg (fun x => hf _)).2 ⟨fun n => (hfibS n).summable, ?_⟩
  exact hg.summable.congr (fun n => (hfibS n).tsum_eq.symm)

theorem p288_any_ofFn (n : ℕ) (v : Fin n → Bool) :
    (List.ofFn v).any id = false ↔ v = fun _ => false := by
  rw [List.any_eq_false, List.forall_mem_ofFn_iff]
  constructor
  · intro h
    funext j
    have hj := h j
    simpa using hj
  · intro h j
    rw [h]
    simp

theorem p288_sum_prod (q : ℝ) (n : ℕ) : ∑ v : Fin n → Bool, ∏ i, mass q (v i) = 1 := by
  rw [← Fintype.prod_sum]
  have h : ∀ i : Fin n, ∑ j : Bool, mass q j = 1 := by
    intro i
    rw [Fintype.sum_bool, p288_mass_true, p288_mass_false]
    ring
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_const_one]

theorem p288_kernel_ofFn (p : ℕ → ℝ) (q : ℝ) (b : Bool) (n : ℕ) (v : Fin n → Bool) :
    kernel p q b (List.ofFn v)
      = if (List.ofFn v).any id = b then p n * (∏ i, mass q (v i)) / mass q b else 0 := by
  rw [kernel, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]

theorem p288_fib_false (p : ℕ → ℝ) (q : ℝ) (n : ℕ) :
    ∑ v : Fin n → Bool, kernel p q false (List.ofFn v) = p n * q ^ n / q := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [p288_kernel_ofFn, if_pos ((p288_any_ofFn n _).2 rfl), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, p288_mass_false]
  · intro v _ hv
    rw [p288_kernel_ofFn, if_neg (fun h => hv ((p288_any_ofFn n v).1 h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem p288_kernel_split (p : ℕ → ℝ) (q : ℝ) (hq : q ≠ 0) (h1 : 1 - q ≠ 0) (l : List Bool) :
    kernel p q true l * (1 - q) + kernel p q false l * q
      = p l.length * (l.map (mass q)).prod := by
  rw [kernel, kernel, p288_mass_true, p288_mass_false]
  cases h : l.any id
  · rw [if_neg (by simp), if_pos rfl, zero_mul, zero_add, div_mul_cancel₀ _ hq]
  · rw [if_pos rfl, if_neg (by simp), zero_mul, add_zero, div_mul_cancel₀ _ h1]

theorem p288_fib_true (p : ℕ → ℝ) (q : ℝ) (hq : q ≠ 0) (h1 : 1 - q ≠ 0) (n : ℕ) :
    ∑ v : Fin n → Bool, kernel p q true (List.ofFn v) = (p n - p n * q ^ n) / (1 - q) := by
  have hsum : ∑ v : Fin n → Bool,
      (kernel p q true (List.ofFn v) * (1 - q) + kernel p q false (List.ofFn v) * q) = p n := by
    have hterm : ∀ v : Fin n → Bool,
        kernel p q true (List.ofFn v) * (1 - q) + kernel p q false (List.ofFn v) * q
          = p n * ∏ i, mass q (v i) := by
      intro v
      rw [p288_kernel_split p q hq h1, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
      simp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.mul_sum, p288_sum_prod, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, p288_fib_false,
    div_mul_cancel₀ _ hq] at hsum
  rw [eq_div_iff h1]
  linarith

end Mo395984Corrected

open OMA.S_mo_395984 Mo395984Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_395984.main := by
  intro p q hp hp1 _ _ hq h1 hfix
  have hm : ∀ b, 0 < mass q b := p288_mass_pos q hq h1
  have hq0 : q ≠ 0 := hq.ne'
  have h10 : 1 - q ≠ 0 := by
    intro h
    linarith
  refine ⟨fun t b => p288_factor p q (fun b => (hm b).ne') t b,
    fun b => ⟨fun bs => p288_nonneg p q hp hm b bs, ?_⟩⟩
  cases b
  · refine p288_hasSum_list _ (fun bs => p288_nonneg p q hp hm false bs)
      (fun n => p n * q ^ n / q) 1 (fun n => p288_fib_false p q n) ?_
    have h := hfix.div_const q
    rw [div_self hq0] at h
    exact h
  · refine p288_hasSum_list _ (fun bs => p288_nonneg p q hp hm true bs)
      (fun n => (p n - p n * q ^ n) / (1 - q)) 1 (fun n => p288_fib_true p q hq0 h10 n) ?_
    have h := (hp1.sub hfix).div_const (1 - q)
    rw [div_self h10] at h
    exact h
