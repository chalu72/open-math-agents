import OMAStatements.S_mo_188642

import Mathlib

/-!
# MathOverflow 188642 without injectivity: a direct limit of compact Hausdorff spaces that is not Hausdorff

Every Y n is the same compact Hausdorff space: two convergent sequences a_k → a_∞ and b_k → b_∞ (the product of the
one-point compactification of ℕ with a two-point space). The map g n sends b_k to a_k for k ≤ n and fixes all other
points; it is continuous because it changes only finitely many isolated points. The direct limit X is the sequence
a_k with two limit points p and q, with the quotient topology from Y 0; the maps ι n are the quotient map. They are
continuous, compatible with the g n, jointly surjective, and X carries the final topology. The sequence a_k converges
in X both to p and to q, so X is not Hausdorff, which refutes the first conjunct of the conclusion.
The lemma `mo188642_genuine` records that X is the direct limit of the system and not a further quotient of it: two
points of a stage with the same image in X are identified at a later stage.
-/

namespace Mo188642Changed
open OMA.S_mo_188642

-- Witness. Y n = Y for every n, where Y = (OnePoint ℕ) × Bool (lifted to the universe of the
-- statement): two convergent sequences a_k = (k, false) -> p' = (∞, false) and
-- b_k = (k, true) -> q' = (∞, true). The bonding map g n sends b_k to a_k for k ≤ n and fixes
-- every other point. X is the direct limit: the points a k (the common class of a_k and b_k),
-- p and q, with the final (coinduced) topology of the canonical map; ι n is that map for every n.
-- In X the sequence a k converges both to p and to q, so X is not Hausdorff.

inductive p268_X.{r} : Type r
  | a (k : ℕ) : p268_X
  | p : p268_X
  | q : p268_X

def p268_pi.{r} : OnePoint ℕ × Bool → p268_X.{r}
  | (some k, _) => p268_X.a k
  | (none, false) => p268_X.p
  | (none, true) => p268_X.q

instance p268_topX.{r} : TopologicalSpace p268_X.{r} :=
  TopologicalSpace.coinduced p268_pi inferInstance

def p268_h (n : ℕ) : OnePoint ℕ → Bool
  | some k => decide (n < k)
  | none => true

def p268_g0 (n : ℕ) (y : OnePoint ℕ × Bool) : OnePoint ℕ × Bool := (y.1, y.2 && p268_h n y.1)

abbrev p268_Y.{t} : Type t := ULift.{t} (OnePoint ℕ × Bool)

def p268_g.{t} (n : ℕ) (y : p268_Y.{t}) : p268_Y.{t} := ULift.up (p268_g0 n y.down)

def p268_i.{r, t} (_ : ℕ) (y : p268_Y.{t}) : p268_X.{r} := p268_pi y.down

-- The transition map Y n -> Y (n + m) of a direct system (composition of m bonding maps).
def p268_iter.{t} {Y : ℕ → Type t} (g : ∀ n, Y n → Y (n + 1)) (n : ℕ) : ∀ m, Y n → Y (n + m)
  | 0 => fun x => x
  | m + 1 => fun x => g (n + m) (p268_iter g n m x)

theorem p268_h_cont (n : ℕ) : Continuous (p268_h n) := by
  rw [OnePoint.continuous_iff_from_nat]
  refine tendsto_atTop_of_eventually_const (i₀ := n + 1) (fun k hk => ?_)
  show decide (n < k) = true
  exact decide_eq_true (by omega)

theorem p268_g_cont.{t} (n : ℕ) : Continuous (p268_g.{t} n) := by
  have h0 : Continuous (p268_g0 n) :=
    continuous_fst.prodMk ((continuous_of_discreteTopology
      (f := fun b : Bool × Bool => b.1 && b.2)).comp
      (continuous_snd.prodMk ((p268_h_cont n).comp continuous_fst)))
  exact continuous_uliftUp.comp (h0.comp continuous_uliftDown)

theorem p268_i_cont.{r, t} (n : ℕ) : Continuous (p268_i.{r, t} n) :=
  continuous_coinduced_rng.comp continuous_uliftDown

theorem p268_comp.{r, t} (n : ℕ) : p268_i.{r, t} (n + 1) ∘ p268_g n = p268_i n := by
  funext y
  obtain ⟨x, c⟩ := y
  cases x <;> cases c <;> rfl

theorem p268_surj.{r, t} : ⋃ n, Set.range (p268_i.{r, t} n) = Set.univ := by
  refine Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨0, ?_⟩)
  cases x with
  | a k => exact ⟨ULift.up (some k, false), rfl⟩
  | p => exact ⟨ULift.up (none, false), rfl⟩
  | q => exact ⟨ULift.up (none, true), rfl⟩

theorem p268_final.{r, t} (s : Set p268_X.{r}) (hs : ∀ n, IsOpen (p268_i.{r, t} n ⁻¹' s)) :
    IsOpen s :=
  isOpen_coinduced.mpr ((hs 0).preimage continuous_uliftUp)

-- The sequence a k converges to p (c = false) and to q (c = true).
theorem p268_tend.{r} (c : Bool) : Filter.Tendsto (fun k : ℕ => (p268_X.a k : p268_X.{r}))
    Filter.atTop (nhds (p268_pi (OnePoint.infty, c))) :=
  (OnePoint.continuous_iff_from_nat (fun x : OnePoint ℕ => p268_pi.{r} (x, c))).mp
    ((continuous_coinduced_rng (f := p268_pi.{r})).comp (Continuous.prodMk_left c))

theorem p268_notT2.{r} : ¬ T2Space p268_X.{r} := by
  intro hT
  have h := tendsto_nhds_unique (p268_tend.{r} false) (p268_tend.{r} true)
  exact p268_X.noConfusion h

theorem p268_iter_some.{t} (n k : ℕ) (c : Bool) (m : ℕ) :
    ∃ c', p268_iter (Y := fun _ => p268_Y.{t}) p268_g n m (ULift.up ((k : OnePoint ℕ), c))
      = ULift.up ((k : OnePoint ℕ), c') := by
  induction m with
  | zero => exact ⟨c, rfl⟩
  | succ m ih =>
    obtain ⟨c', hc⟩ := ih
    refine ⟨c' && decide (n + m < k), ?_⟩
    show p268_g (n + m) (p268_iter (Y := fun _ => p268_Y.{t}) p268_g n m
      (ULift.up ((k : OnePoint ℕ), c))) = _
    rw [hc]
    rfl

theorem p268_iter_merge.{t} (n k : ℕ) (c : Bool) :
    p268_iter (Y := fun _ => p268_Y.{t}) p268_g n (k + 1) (ULift.up ((k : OnePoint ℕ), c))
      = ULift.up ((k : OnePoint ℕ), false) := by
  obtain ⟨c', hc⟩ := p268_iter_some.{t} n k c k
  show p268_g (n + k) (p268_iter (Y := fun _ => p268_Y.{t}) p268_g n k
    (ULift.up ((k : OnePoint ℕ), c))) = _
  rw [hc]
  show ULift.up ((k : OnePoint ℕ), c' && decide (n + k < k)) = _
  rw [decide_eq_false (by omega), Bool.and_false]

-- The witness is a genuine direct limit: two points of a stage Y n with the same image in X
-- already coincide in a later stage Y (n + m). (Together with the joint surjectivity p268_surj
-- and the final topology p268_final this characterises X as the direct limit of the system.)
theorem mo188642_genuine.{r, t} (n : ℕ) (x y : p268_Y.{t})
    (hxy : p268_i.{r, t} n x = p268_i.{r, t} n y) :
    ∃ m, p268_iter (Y := fun _ => p268_Y.{t}) p268_g n m x
      = p268_iter (Y := fun _ => p268_Y.{t}) p268_g n m y := by
  obtain ⟨x0, c⟩ := x
  obtain ⟨y0, d⟩ := y
  cases x0 with
  | infty =>
    cases y0 with
    | infty =>
      refine ⟨0, ?_⟩
      cases c <;> cases d <;> first | rfl | exact p268_X.noConfusion hxy
    | coe j => cases c <;> exact p268_X.noConfusion hxy
  | coe k =>
    cases y0 with
    | infty => cases d <;> exact p268_X.noConfusion hxy
    | coe j =>
      have hkj : k = j := p268_X.a.inj hxy
      subst hkj
      exact ⟨k + 1, by rw [p268_iter_merge, p268_iter_merge]⟩

end Mo188642Changed

open OMA.S_mo_188642 Mo188642Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188642.main) := by
  intro h
  exact p268_notT2 (h p268_X (fun _ => p268_Y) p268_g p268_i p268_g_cont p268_i_cont
    p268_comp p268_surj p268_final).1
