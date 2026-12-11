import OMAStatements.S_oeis_a283646

import Mathlib

/-!
# OEIS A283646 (x-axis of the 2D Rule 694): the g.f. and the recurrence for n > 15

The triangle of cells next to the tip of the axis has period 16 in the stage (light cone), and behind it a strip of
certified cells of period 8 in x is stable by a local criterion. This gives the axis for every stage from 15 on.
-/

namespace A283646Corrected
open OMA.S_oeis_a283646 PowerSeries

/-- Rule 694 as a function of the cell and its four neighbours: an ON cell stays ON unless exactly one
neighbour is ON, an OFF cell turns ON iff one or two neighbours are ON. -/
def p57_nx (c l r d u : Bool) : Bool :=
  Nat.testBit 694 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem p57_succ (t : ℕ) (x y : ℤ) : state 694 (t + 1) x y =
    p57_nx (state 694 t x y) (state 694 t (x - 1) y) (state 694 t (x + 1) y) (state 694 t x (y - 1))
      (state 694 t x (y + 1)) := rfl

theorem p57_zero (x y : ℤ) : state 694 0 x y = decide (x = 0 ∧ y = 0) := rfl

theorem p57_ev (t : ℕ) (x y xm xp ym yp : ℤ)
    (hxm : xm = x - 1) (hxp : xp = x + 1) (hym : ym = y - 1) (hyp : yp = y + 1) :
    state 694 (t + 1) x y = p57_nx (state 694 t x y) (state 694 t xm y) (state 694 t xp y)
      (state 694 t x ym) (state 694 t x yp) := by
  subst hxm hxp hym hyp
  rfl

theorem p57_k_lr : ∀ d u : Bool, p57_nx true true true d u = true := by decide
theorem p57_k_ld : ∀ r u : Bool, p57_nx true true r true u = true := by decide
theorem p57_k_lu : ∀ r d : Bool, p57_nx true true r d true = true := by decide
theorem p57_k_rd : ∀ l u : Bool, p57_nx true l true true u = true := by decide
theorem p57_k_ru : ∀ l d : Bool, p57_nx true l true d true = true := by decide
theorem p57_k_du : ∀ l r : Bool, p57_nx true l r true true = true := by decide
theorem p57_o_lrd : ∀ u : Bool, p57_nx false true true true u = false := by decide
theorem p57_o_lru : ∀ d : Bool, p57_nx false true true d true = false := by decide
theorem p57_o_ldu : ∀ r : Bool, p57_nx false true r true true = false := by decide
theorem p57_o_rdu : ∀ l : Bool, p57_nx false l true true true = false := by decide
theorem p57_n0 : p57_nx false false false false false = false := by decide

/-- Light cone: outside the diamond `|x| + |y| ≤ n` every cell is OFF. -/
theorem p57_far (n : ℕ) : ∀ x y : ℤ,
    ((n : ℤ) < x + y ∨ (n : ℤ) < x - y ∨ (n : ℤ) < y - x ∨ (n : ℤ) < -x - y) →
    state 694 n x y = false := by
  induction n with
  | zero =>
    intro x y h
    rw [p57_zero]
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x y h
    rw [p57_succ, ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    exact p57_n0

/-- Reflection `y ↦ -y`. -/
theorem p57_symy (n : ℕ) : ∀ x y : ℤ, state 694 n x (-y) = state 694 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p57_zero, p57_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 694 n x (-y - 1) = state 694 n x (y + 1) := by
      rw [show -y - 1 = -(y + 1) by ring]
      exact ih x (y + 1)
    have h2 : state 694 n x (-y + 1) = state 694 n x (y - 1) := by
      rw [show -y + 1 = -(y - 1) by ring]
      exact ih x (y - 1)
    rw [p57_succ, p57_succ, ih x y, ih (x - 1) y, ih (x + 1) y, h1, h2]
    unfold p57_nx
    congr 1
    omega

/-- Reflection `x ↦ -x`. -/
theorem p57_symx (n : ℕ) : ∀ x y : ℤ, state 694 n (-x) y = state 694 n x y := by
  induction n with
  | zero =>
    intro x y
    rw [p57_zero, p57_zero, decide_eq_decide]
    omega
  | succ n ih =>
    intro x y
    have h1 : state 694 n (-x - 1) y = state 694 n (x + 1) y := by
      rw [show -x - 1 = -(x + 1) by ring]
      exact ih (x + 1) y
    have h2 : state 694 n (-x + 1) y = state 694 n (x - 1) y := by
      rw [show -x + 1 = -(x - 1) by ring]
      exact ih (x - 1) y
    rw [p57_succ, p57_succ, ih x y, ih x (y - 1), ih x (y + 1), h1, h2]
    unfold p57_nx
    congr 1
    omega

/-- A stage stored as a bit mask of the window `|x|, |y| ≤ w`. -/
def p57_look (w L : ℕ) (x y : ℤ) : Bool :=
  decide (-(w : ℤ) ≤ x ∧ x ≤ (w : ℤ) ∧ -(w : ℤ) ≤ y ∧ y ≤ (w : ℤ)) &&
    L.testBit ((y + (w : ℤ)).toNat * (2 * w + 1) + (x + (w : ℤ)).toNat)

theorem p57_look_far (w L : ℕ) (x y : ℤ) (h : x < -(w : ℤ) ∨ (w : ℤ) < x ∨ y < -(w : ℤ) ∨ (w : ℤ) < y) :
    p57_look w L x y = false := by
  unfold p57_look
  rw [decide_eq_false (by omega)]
  rfl

theorem p57_stage (t w L L' : ℕ) (ht : t ≤ w)
    (h : ∀ x y : ℤ, state 694 t x y = p57_look w L x y)
    (hd : ∀ i : ℕ, i < 2 * (w + 1) + 1 → ∀ j : ℕ, j < 2 * (w + 1) + 1 →
      p57_nx (p57_look w L ((i : ℤ) - ((w + 1 : ℕ) : ℤ)) ((j : ℤ) - ((w + 1 : ℕ) : ℤ)))
        (p57_look w L ((i : ℤ) - ((w + 1 : ℕ) : ℤ) - 1) ((j : ℤ) - ((w + 1 : ℕ) : ℤ)))
        (p57_look w L ((i : ℤ) - ((w + 1 : ℕ) : ℤ) + 1) ((j : ℤ) - ((w + 1 : ℕ) : ℤ)))
        (p57_look w L ((i : ℤ) - ((w + 1 : ℕ) : ℤ)) ((j : ℤ) - ((w + 1 : ℕ) : ℤ) - 1))
        (p57_look w L ((i : ℤ) - ((w + 1 : ℕ) : ℤ)) ((j : ℤ) - ((w + 1 : ℕ) : ℤ) + 1))
        = p57_look (w + 1) L' ((i : ℤ) - ((w + 1 : ℕ) : ℤ)) ((j : ℤ) - ((w + 1 : ℕ) : ℤ))) :
    ∀ x y : ℤ, state 694 (t + 1) x y = p57_look (w + 1) L' x y := by
  intro x y
  by_cases hb : x < -((w + 1 : ℕ) : ℤ) ∨ ((w + 1 : ℕ) : ℤ) < x ∨ y < -((w + 1 : ℕ) : ℤ) ∨ ((w + 1 : ℕ) : ℤ) < y
  · rw [p57_look_far (w + 1) L' x y hb, p57_far (t + 1) x y (by omega)]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + ((w + 1 : ℕ) : ℤ) by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y + ((w + 1 : ℕ) : ℤ) by omega)
    obtain rfl : x = (i : ℤ) - ((w + 1 : ℕ) : ℤ) := by omega
    obtain rfl : y = (j : ℤ) - ((w + 1 : ℕ) : ℤ) := by omega
    rw [p57_succ, h, h, h, h, h]
    exact hd i (by omega) j (by omega)

theorem p57_E0 : ∀ x y : ℤ, state 694 0 x y = p57_look 0 0x1 x y := by
  intro x y
  rw [p57_zero]
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    decide +kernel
  · rw [decide_eq_false h, p57_look_far 0 0x1 x y (by omega)]

theorem p57_E1 : ∀ x y : ℤ, state 694 1 x y = p57_look 1 0xba x y :=
  p57_stage 0 0 0x1 0xba (by norm_num) p57_E0 (by decide +kernel)
theorem p57_E2 : ∀ x y : ℤ, state 694 2 x y = p57_look 2 0x455544 x y :=
  p57_stage 1 1 0xba 0x455544 (by norm_num) p57_E1 (by decide +kernel)
theorem p57_E3 : ∀ x y : ℤ, state 694 3 x y = p57_look 3 0x20e36d6d8e08 x y :=
  p57_stage 2 2 0x455544 0x20e36d6d8e08 (by norm_num) p57_E2 (by decide +kernel)
theorem p57_E4 : ∀ x y : ℤ, state 694 4 x y = p57_look 4 0x10141f1dd55771f05010 x y :=
  p57_stage 3 3 0x20e36d6d8e08 0x10141f1dd55771f05010 (by norm_num) p57_E3 (by decide +kernel)
theorem p57_E5 : ∀ x y : ℤ, state 694 5 x y = p57_look 5 0x80380883f8b6b55ada3f822038020 x y :=
  p57_stage 4 4 0x10141f1dd55771f05010 0x80380883f8b6b55ada3f822038020 (by norm_num) p57_E4 (by decide +kernel)
theorem p57_E6 : ∀ x y : ℤ, state 694 6 x y = p57_look 6 0x4005005404905f44d95d753645f41240540140040 x y :=
  p57_stage 5 5 0x80380883f8b6b55ada3f822038020 0x4005005404905f44d95d753645f41240540140040 (by norm_num) p57_E5 (by decide +kernel)
theorem p57_E7 : ∀ x y : ℤ, state 694 7 x y = p57_look 7 0x2000e003600c603760df63776cd66ddd8df60dd80c600d800e00080 x y :=
  p57_stage 6 6 0x4005005404905f44d95d753645f41240540140040 0x2000e003600c603760df63776cd66ddd8df60dd80c600d800e00080 (by norm_num) p57_E6 (by decide +kernel)
theorem p57_E8 : ∀ x y : ℤ, state 694 8 x y = p57_look 8 0x100014001f001dc01d701ddc1df71dddd5d7577771df7077701d70077001f0005000100 x y :=
  p57_stage 7 7 0x2000e003600c603760df63776cd66ddd8df60dd80c600d800e00080 0x100014001f001dc01d701ddc1df71dddd5d7577771df7077701d70077001f0005000100 (by norm_num) p57_E7 (by decide +kernel)
theorem p57_E9 : ∀ x y : ℤ, state 694 9 x y = p57_look 9 0x80003800088003f800f7803c780f7783df78b776b4d65addda3df783dde03c7803de003f8002200038000200 x y :=
  p57_stage 8 8 0x100014001f001dc01d701ddc1df71dddd5d7577771df7077701d70077001f0005000100 0x80003800088003f800f7803c780f7783df78b776b4d65addda3df783dde03c7803de003f8002200038000200 (by norm_num) p57_E8 (by decide +kernel)
theorem p57_E10 : ∀ x y : ℤ, state 694 10 x y = p57_look 10 0x400005000054000490007fc007df007d7c07ddf05df744ddd95dd775377645df741f77c07d7c01f7c007fc0012400054000140000400 x y :=
  p57_stage 9 9 0x80003800088003f800f7803c780f7783df78b776b4d65addda3df783dde03c7803de003f8002200038000200 0x400005000054000490007fc007df007d7c07ddf05df744ddd95dd775377645df741f77c07d7c01f7c007fc0012400054000140000400 (by norm_num) p57_E9 (by decide +kernel)
theorem p57_E11 : ∀ x y : ℤ, state 694 11 x y = p57_look 11 0x200000e0000360000c6000272000ffe003f7e00fc7e02f77a0ddf76377776ccd666ddddd8ddf760bdde80fc7e00fdf800ffe0009c8000c60000d80000e00000800 x y :=
  p57_stage 10 10 0x400005000054000490007fc007df007d7c07ddf05df744ddd95dd775377645df741f77c07d7c01f7c007fc0012400054000140000400 0x200000e0000360000c6000272000ffe003f7e00fc7e02f77a0ddf76377776ccd666ddddd8ddf760bdde80fc7e00fdf800ffe0009c8000c60000d80000e00000800 (by norm_num) p57_E10 (by decide +kernel)
theorem p57_E12 : ∀ x y : ℤ, state 694 12 x y = p57_look 12 0x1000001400001f00001dc00015500011c4001fff001fdfc017d7d013dde41ddf771dddddd5dd7757777771ddf7704f779017d7d007f7f001fff00047100015500007700001f000005000001000 x y :=
  p57_stage 11 11 0x200000e0000360000c6000272000ffe003f7e00fc7e02f77a0ddf76377776ccd666ddddd8ddf760bdde80fc7e00fdf800ffe0009c8000c60000d80000e00000800 0x1000001400001f00001dc00015500011c4001fff001fdfc017d7d013dde41ddf771dddddd5dd7757777771ddf7704f779017d7d007f7f001fff00047100015500007700001f000005000001000 (by norm_num) p57_E11 (by decide +kernel)
theorem p57_E13 : ∀ x y : ℤ, state 694 13 x y = p57_look 13 0x80000038000008800003f80000b6800030180009748003fff800bf7e8037c7d809f77c839df738b77776b4cd665addddda39df73827ddf2037c7d802fdfa003fff80025d200030180002da00003f80000220000038000002000 x y :=
  p57_stage 12 12 0x1000001400001f00001dc00015500011c4001fff001fdfc017d7d013dde41ddf771dddddd5dd7757777771ddf7704f779017d7d007f7f001fff00047100015500007700001f000005000001000 0x80000038000008800003f80000b6800030180009748003fff800bf7e8037c7d809f77c839df738b77776b4cd665addddda39df73827ddf2037c7d802fdfa003fff80025d200030180002da00003f80000220000038000002000 (by norm_num) p57_E12 (by decide +kernel)
theorem p57_E14 : ∀ x y : ℤ, state 694 14 x y = p57_look 14 0x40000005000000540000049000005f400004d900005ff400041c10005fff4004fdf90057d7d404bdde905ddf7744fdddf95ddd77753f777e45ddf77412f77a4057d7d4013f7e4005fff400107040005ff4000136400005f40000124000005400000140000004000 x y :=
  p57_stage 13 13 0x80000038000008800003f80000b6800030180009748003fff800bf7e8037c7d809f77c839df738b77776b4cd665addddda39df73827ddf2037c7d802fdfa003fff80025d200030180002da00003f80000220000038000002000 0x40000005000000540000049000005f400004d900005ff400041c10005fff4004fdf90057d7d404bdde905ddf7744fdddf95ddd77753f777e45ddf77412f77a4057d7d4013f7e4005fff400107040005ff4000136400005f40000124000005400000140000004000 (by norm_num) p57_E13 (by decide +kernel)
theorem p57_E15 : ∀ x y : ℤ, state 694 15 x y = p57_look 15 0x20000000e00000036000000c60000037600000df6000037760000cfe600037776000dfff60037f7f600cfc7e6037f77f60dddf77637f777f6cdcd6766dfdddfd8dddf7760dfddfd80cfc7e600dfdfd800dfff6000dddd8000cfe60000ddd80000df600000dd800000c6000000d8000000e00000008000 x y :=
  p57_stage 14 14 0x40000005000000540000049000005f400004d900005ff400041c10005fff4004fdf90057d7d404bdde905ddf7744fdddf95ddd77753f777e45ddf77412f77a4057d7d4013f7e4005fff400107040005ff4000136400005f40000124000005400000140000004000 0x20000000e00000036000000c60000037600000df6000037760000cfe600037776000dfff60037f7f600cfc7e6037f77f60dddf77637f777f6cdcd6766dfdddfd8dddf7760dfddfd80cfc7e600dfdfd800dfff6000dddd8000cfe60000ddd80000df600000dd800000c6000000d8000000e00000008000 (by norm_num) p57_E14 (by decide +kernel)
theorem p57_E16 : ∀ x y : ℤ, state 694 16 x y = p57_look 16 0x10000000140000001f0000001dc000001d7000001ddc00001df700001dddc0001dff70001ddddc001dfff7001dfdfdc01dfd7f701dfddfdc1dddf7771dfdddfdd5ddd777577f777f71dddf777077f77f701dfd7f70077f7f7001dfff7000777770001dff70000777700001df700000777000001d7000000770000001f00000005000000010000 x y :=
  p57_stage 15 15 0x20000000e00000036000000c60000037600000df6000037760000cfe600037776000dfff60037f7f600cfc7e6037f77f60dddf77637f777f6cdcd6766dfdddfd8dddf7760dfddfd80cfc7e600dfdfd800dfff6000dddd8000cfe60000ddd80000df600000dd800000c6000000d8000000e00000008000 0x10000000140000001f0000001dc000001d7000001ddc00001df700001dddc0001dff70001ddddc001dfff7001dfdfdc01dfd7f701dfddfdc1dddf7771dfdddfdd5ddd777577f777f71dddf777077f77f701dfd7f70077f7f7001dfff7000777770001dff70000777700001df700000777000001d7000000770000001f00000005000000010000 (by norm_num) p57_E15 (by decide +kernel)

/-- The tip triangle: cell `(t - i, j)` at a stage `t ≥ 15` with `t % 16 = p`, as bit masks. -/
def p57_Tl : ℕ → ℕ
  | 0 => 0x1dfddfdc77f5fdc1dfdfdc077ffdc01ddddc0077fdc001dddc00077dc0001ddc000075c00001dc000007c00000140000004000
  | 1 => 0x1efe3fbc7bfbfbc1efffbc07bbbbc01effbc007bbbc001efbc0007bbc0001e3c00007bc00001fc0000044000001c0000004000
  | 2 => 0x1f7f7f7c7dfff7c1f7777c07dff7c01f777c007df7c001f77c0007d7c0001f7c00007fc0000124000005400000140000004000
  | 3 => 0x1fbffefc7eeeefc1fbfefc07eeefc01fbefc007eefc001f8fc0007efc0001ffc00004e4000018c000006c000001c0000004000
  | 4 => 0x1fddddfc7f7fdfc1fdddfc07f7dfc01fddfc007f5fc001fdfc0007ffc00011c4000055400001dc000007c00000140000004000
  | 5 => 0x1feffbfc7fbbbfc1fefbfc07fbbfc01fe3fc007fbfc001fffc0004ba4000180c00005b400001fc0000044000001c0000004000
  | 6 => 0x1ff777fc7fdf7fc1ff77fc07fd7fc01ff7fc007fffc00107040005ff4000136400005f40000124000005400000140000004000
  | 7 => 0x1ffbeffc7feeffc1ff8ffc07feffc01ffffc004eee40019fcc0006eec0001bec00006ec000018c000006c000001c0000004000
  | 8 => 0x1ffddffc7ff5ffc1ffdffc07ffffc011ddc40057fd4001dddc00077dc0001ddc000075c00001dc000007c00000140000004000
  | 9 => 0x1ffe3ffc7ffbffc1fffffc04bbba4018ff8c005bbb4001efbc0007bbc0001e3c00007bc00001fc0000044000001c0000004000
  | 10 => 0x1fff7ffc7fffffc107770405dff740137764005df74001f77c0007d7c0001f7c00007fc0000124000005400000140000004000
  | 11 => 0x1ffffffc4eeeee419bfecc06eeeec01bbeec005eef4001f8fc0007efc0001ffc00004e4000018c000006c000001c0000004000
  | 12 => 0x11ddddc4577fdd41dddddc0777ddc013dde4005f5f4001fdfc0007ffc00011c4000055400001dc000007c00000140000004000
  | 13 => 0x18effb8c5bbbbb41cefb9c04fbbe401be3ec005fbf4001fffc0004ba4000180c00005b400001fc0000044000001c0000004000
  | 14 => 0x137777645ddf77412f77a4057d7d4013f7e4005fff400107040005ff4000136400005f40000124000005400000140000004000
  | 15 => 0x1bbbeeec6feefec19f8fcc06fefec01bffec006eeec0019fcc0006eec0001bec00006ec000018c000006c000001c0000004000
  | _ => 0

def p57_T (p : ℕ) (i j : ℤ) : Bool :=
  decide (0 ≤ i ∧ i ≤ 13 ∧ -i ≤ j ∧ j ≤ i) && (p57_Tl p).testBit (i.toNat * 29 + (j + 14).toNat)

theorem p57_Tfar (p : ℕ) (i j : ℤ) (h : i < 0 ∨ i < j ∨ j < -i) : p57_T p i j = false := by
  unfold p57_T
  rw [decide_eq_false (by omega)]
  rfl

theorem p57_td0 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 0 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 0 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 0 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 0 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 0 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 1 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td1 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 1 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 1 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 1 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 1 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 1 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 2 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td2 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 2 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 2 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 2 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 2 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 2 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 3 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td3 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 3 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 3 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 3 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 3 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 3 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 4 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td4 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 4 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 4 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 4 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 4 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 4 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 5 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td5 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 5 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 5 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 5 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 5 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 5 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 6 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td6 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 6 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 6 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 6 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 6 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 6 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 7 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td7 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 7 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 7 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 7 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 7 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 7 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 8 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td8 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 8 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 8 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 8 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 8 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 8 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 9 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td9 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 9 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 9 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 9 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 9 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 9 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 10 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td10 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 10 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 10 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 10 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 10 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 10 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 11 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td11 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 11 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 11 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 11 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 11 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 11 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 12 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td12 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 12 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 12 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 12 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 12 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 12 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 13 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td13 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 13 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 13 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 13 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 13 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 13 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 14 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td14 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 14 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 14 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 14 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 14 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 14 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 15 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td15 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T 15 ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T 15 (i : ℤ) ((j : ℤ) - 14))
      (p57_T 15 ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T 15 ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T 15 ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T 0 (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel
theorem p57_td (p : ℕ) (hp : p < 16) : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_nx (p57_T p ((i : ℤ) - 1) ((j : ℤ) - 14)) (p57_T p (i : ℤ) ((j : ℤ) - 14))
      (p57_T p ((i : ℤ) - 2) ((j : ℤ) - 14)) (p57_T p ((i : ℤ) - 1) ((j : ℤ) - 14 - 1))
      (p57_T p ((i : ℤ) - 1) ((j : ℤ) - 14 + 1)) = p57_T ((p + 1) % 16) (i : ℤ) ((j : ℤ) - 14) := by
  interval_cases p
  · exact p57_td0
  · exact p57_td1
  · exact p57_td2
  · exact p57_td3
  · exact p57_td4
  · exact p57_td5
  · exact p57_td6
  · exact p57_td7
  · exact p57_td8
  · exact p57_td9
  · exact p57_td10
  · exact p57_td11
  · exact p57_td12
  · exact p57_td13
  · exact p57_td14
  · exact p57_td15

/-- The tip triangle of size 13 follows the periodic table. -/
def p57_Tp (t : ℕ) : Prop :=
  ∀ i j : ℤ, i ≤ 13 → state 694 t ((t : ℤ) - i) j = p57_T (t % 16) i j

theorem p57_tipstep (t : ℕ) (hT : p57_Tp t) : p57_Tp (t + 1) := by
  unfold p57_Tp at hT ⊢
  intro i j hi
  by_cases hf : i < 0 ∨ i < j ∨ j < -i
  · rw [p57_Tfar _ i j hf, p57_far (t + 1) (((t + 1 : ℕ) : ℤ) - i) j (by omega)]
  · have e0 : ((t + 1 : ℕ) : ℤ) - i = (t : ℤ) - (i - 1) := by
      push_cast
      ring
    rw [e0, p57_ev t ((t : ℤ) - (i - 1)) j ((t : ℤ) - i) ((t : ℤ) - (i - 2)) (j - 1) (j + 1)
      (by ring) (by ring) rfl rfl,
      hT (i - 1) j (by omega), hT i j hi, hT (i - 2) j (by omega), hT (i - 1) (j - 1) (by omega),
      hT (i - 1) (j + 1) (by omega)]
    obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    obtain ⟨j', hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + 14 by omega)
    obtain rfl : j = (j' : ℤ) - 14 := by omega
    rw [show (t + 1) % 16 = (t % 16 + 1) % 16 by omega]
    exact p57_td (t % 16) (Nat.mod_lt _ (by norm_num)) i' (by omega) j' (by omega)

def p57_P_on0 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → (x % 4 = 2 ∨ x % 4 = 3 ∨ x % 8 = 0) → state 694 (t) x 0 = true
def p57_P_of0 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 4 = 1 → state 694 (t) x 0 = false
def p57_P_ble (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 = 4 → (t) % 2 = 0 → state 694 (t) x 0 = true
def p57_P_blo (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 = 4 → (t) % 2 = 1 → state 694 (t) x 0 = false
def p57_P_on1 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → (x ≠ 0 ∧ x % 8 ≠ 4) → state 694 (t) x 1 = true
def p57_P_of1 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → (x = 0 ∨ x % 8 = 4) → state 694 (t) x 1 = false
def p57_P_on2 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 4 ≠ 3 → state 694 (t) x 2 = true
def p57_P_of2 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 4 = 3 → state 694 (t) x 2 = false
def p57_P_on3 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 ≠ 2 → state 694 (t) x 3 = true
def p57_P_of3 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 = 2 → state 694 (t) x 3 = false
def p57_P_on4 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → (x ≠ 0 ∧ x % 8 ≠ 1) → state 694 (t) x 4 = true
def p57_P_of4 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 = 1 → state 694 (t) x 4 = false
def p57_P_on5 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 ≠ 0 → state 694 (t) x 5 = true
def p57_P_of5 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 = 0 → state 694 (t) x 5 = false
def p57_P_on6 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 ≠ 7 → state 694 (t) x 6 = true
def p57_P_of6 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → x % 8 = 7 → state 694 (t) x 6 = false
def p57_P_on7 (t : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x + 12 ≤ (t : ℤ) → (x % 8 = 0 ∨ x % 8 = 1) → state 694 (t) x 7 = true

/-- The invariant: periodic tip triangle and the certified cells of rows 0..7 behind it. -/
def p57_I (t : ℕ) : Prop :=
  p57_Tp t ∧ p57_P_on0 t ∧ p57_P_of0 t ∧ p57_P_ble t ∧ p57_P_blo t ∧ p57_P_on1 t ∧ p57_P_of1 t ∧ p57_P_on2 t ∧ p57_P_of2 t ∧ p57_P_on3 t ∧ p57_P_of3 t ∧ p57_P_on4 t ∧ p57_P_of4 t ∧ p57_P_on5 t ∧ p57_P_of5 t ∧ p57_P_on6 t ∧ p57_P_of6 t ∧ p57_P_on7 t

theorem p57_I_tip (t : ℕ) (hI : p57_I t) : p57_Tp t := by
  unfold p57_I at hI
  exact hI.1

theorem p57_j_on0 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : (x % 4 = 2 ∨ x % 4 = 3 ∨ x % 8 = 0)) : state 694 t x 0 = true := by
  have h := hT ((t : ℤ) - x) 0 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of0 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 4 = 1) : state 694 t x 0 = false := by
  have h := hT ((t : ℤ) - x) 0 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_ble (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 = 4) (ht : t % 2 = 0) : state 694 t x 0 = true := by
  have h := hT ((t : ℤ) - x) 0 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_blo (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 = 4) (ht : t % 2 = 1) : state 694 t x 0 = false := by
  have h := hT ((t : ℤ) - x) 0 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on1 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : (x ≠ 0 ∧ x % 8 ≠ 4)) : state 694 t x 1 = true := by
  have h := hT ((t : ℤ) - x) 1 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of1 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : (x = 0 ∨ x % 8 = 4)) : state 694 t x 1 = false := by
  have h := hT ((t : ℤ) - x) 1 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on2 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 4 ≠ 3) : state 694 t x 2 = true := by
  have h := hT ((t : ℤ) - x) 2 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of2 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 4 = 3) : state 694 t x 2 = false := by
  have h := hT ((t : ℤ) - x) 2 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on3 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 ≠ 2) : state 694 t x 3 = true := by
  have h := hT ((t : ℤ) - x) 3 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of3 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 = 2) : state 694 t x 3 = false := by
  have h := hT ((t : ℤ) - x) 3 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on4 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : (x ≠ 0 ∧ x % 8 ≠ 1)) : state 694 t x 4 = true := by
  have h := hT ((t : ℤ) - x) 4 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of4 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 = 1) : state 694 t x 4 = false := by
  have h := hT ((t : ℤ) - x) 4 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on5 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 ≠ 0) : state 694 t x 5 = true := by
  have h := hT ((t : ℤ) - x) 5 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of5 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 = 0) : state 694 t x 5 = false := by
  have h := hT ((t : ℤ) - x) 5 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on6 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 ≠ 7) : state 694 t x 6 = true := by
  have h := hT ((t : ℤ) - x) 6 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_of6 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : x % 8 = 7) : state 694 t x 6 = false := by
  have h := hT ((t : ℤ) - x) 6 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel
theorem p57_j_on7 (t : ℕ) (hT : p57_Tp t) (h15 : 15 ≤ t) (x : ℤ) (h1 : (t : ℤ) ≤ x + 13)
    (h2 : x + 12 ≤ (t : ℤ)) (hc : (x % 8 = 0 ∨ x % 8 = 1)) : state 694 t x 7 = true := by
  have h := hT ((t : ℤ) - x) 7 (by omega)
  rw [show (t : ℤ) - ((t : ℤ) - x) = x by ring] at h
  rw [h]
  have hp : t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases (show (t : ℤ) - x = 12 ∨ (t : ℤ) - x = 13 by omega) with e | e
  all_goals
    rw [e]
    generalize hpp : t % 16 = p at hp ⊢
    interval_cases p <;> first | (exfalso; omega) | decide +kernel

theorem p57_c_on0_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 0 (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 0 = true := on0 0 (by omega) (by omega) (by omega)
  have hl : state 694 t (-1) 0 = false := by
    rw [p57_symx]
    exact of0 1 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 0 = false := of0 1 (by omega) (by omega) (by omega)
  have hd : state 694 t 0 (-1) = false := by
    rw [p57_symy]
    exact of1 0 (by omega) (by omega) (by omega)
  have hu : state 694 t 0 1 = false := of1 0 (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd, hu]
  decide

theorem p57_c_on0_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 0 (8 * q - 1) (8 * q + 1) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 0 = true := on0 (8 * q) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q - 1) 0 = true := on0 (8 * q - 1) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q) 1 = true := on1 (8 * q) (by omega) (by omega) (by omega)
  rw [hc, hl, hu]
  exact p57_k_lu _ _

theorem p57_c_on0_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 0 (8 * q + 1) (8 * q + 3) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 0 = true := on0 (8 * q + 2) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 3) 0 = true := on0 (8 * q + 3) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 2) 1 = true := on1 (8 * q + 2) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on0_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 0 (8 * q + 2) (8 * q + 4) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 0 = true := on0 (8 * q + 3) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 2) 0 = true := on0 (8 * q + 2) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 3) 1 = true := on1 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hl, hu]
  exact p57_k_lu _ _

theorem p57_c_on0_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 0 (8 * q + 5) (8 * q + 7) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 0 = true := on0 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 7) 0 = true := on0 (8 * q + 7) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 6) 1 = true := on1 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on0_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 0 (8 * q + 6) (8 * q + 8) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 0 = true := on0 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 0 = true := on0 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 8) 0 = true := on0 (8 * q + 8) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_of0_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 0 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 0 (8 * q) (8 * q + 2) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 0 = false := of0 (8 * q + 1) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q) 0 = true := on0 (8 * q) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 2) 0 = true := on0 (8 * q + 2) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 1) 1 = true := on1 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hu]
  exact p57_o_lru _

theorem p57_c_of0_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 0 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 0 (8 * q + 4) (8 * q + 6) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 0 = false := of0 (8 * q + 5) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 0 = true := on0 (8 * q + 6) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 5) (-1) = true := by
    rw [p57_symy]
    exact on1 (8 * q + 5) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 5) 1 = true := on1 (8 * q + 5) (by omega) (by omega) (by omega)
  rw [hc, hr, hd, hu]
  exact p57_o_rdu _

theorem p57_c_ble_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) (ht : (t + 1) % 2 = 0) :
    state 694 (t + 1) (8 * q + 4) 0 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 0 (8 * q + 3) (8 * q + 5) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 0 = false := blo (8 * q + 4) (by omega) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 0 = true := on0 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 0 = false := of0 (8 * q + 5) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 4) (-1) = false := by
    rw [p57_symy]
    exact of1 (8 * q + 4) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 4) 1 = false := of1 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd, hu]
  decide

theorem p57_c_blo_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) (ht : (t + 1) % 2 = 1) :
    state 694 (t + 1) (8 * q + 4) 0 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 0 (8 * q + 3) (8 * q + 5) (-1) 1 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 0 = true := ble (8 * q + 4) (by omega) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 0 = true := on0 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 0 = false := of0 (8 * q + 5) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 4) (-1) = false := by
    rw [p57_symy]
    exact of1 (8 * q + 4) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 4) 1 = false := of1 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd, hu]
  decide

theorem p57_c_on1_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 1 (8 * q - 1) (8 * q + 1) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 1 = true := on1 (8 * q) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q - 1) 1 = true := on1 (8 * q - 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 1) 1 = true := on1 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on1_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 1 (8 * q) (8 * q + 2) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 1 = true := on1 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 2) 1 = true := on1 (8 * q + 2) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 1) 2 = true := on2 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on1_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 1 (8 * q + 1) (8 * q + 3) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 1 = true := on1 (8 * q + 2) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 1) 1 = true := on1 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 3) 1 = true := on1 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on1_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 1 (8 * q + 2) (8 * q + 4) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 1 = true := on1 (8 * q + 3) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 2) 1 = true := on1 (8 * q + 2) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 3) 0 = true := on0 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_on1_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 1 (8 * q + 4) (8 * q + 6) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 1 = true := on1 (8 * q + 5) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 1 = true := on1 (8 * q + 6) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 5) 2 = true := on2 (8 * q + 5) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on1_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 1 (8 * q + 5) (8 * q + 7) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 1 = true := on1 (8 * q + 6) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 5) 1 = true := on1 (8 * q + 5) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 7) 1 = true := on1 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on1_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 1 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 1 (8 * q + 6) (8 * q + 8) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 1 = true := on1 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 1 = true := on1 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 8) 1 = true := on1 (8 * q + 8) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_of1_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 1 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 1 (-1) 1 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 1 = false := of1 0 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 1 = true := on1 1 (by omega) (by omega) (by omega)
  have hd : state 694 t 0 0 = true := on0 0 (by omega) (by omega) (by omega)
  have hu : state 694 t 0 2 = true := on2 0 (by omega) (by omega) (by omega)
  rw [hc, hr, hd, hu]
  exact p57_o_rdu _

theorem p57_c_of1_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 4) 1 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 1 (8 * q + 3) (8 * q + 5) 0 2 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 1 = false := of1 (8 * q + 4) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 1 = true := on1 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 1 = true := on1 (8 * q + 5) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 4) 2 = true := on2 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hu]
  exact p57_o_lru _

theorem p57_c_on2_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 2 (-1) 1 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 2 = true := on2 0 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 2 = true := on2 1 (by omega) (by omega) (by omega)
  have hu : state 694 t 0 3 = true := on3 0 (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on2_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 2 (8 * q - 1) (8 * q + 1) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 2 = true := on2 (8 * q) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 1) 2 = true := on2 (8 * q + 1) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q) 1 = true := on1 (8 * q) (by omega) (by omega) (by omega)
  rw [hc, hr, hd]
  exact p57_k_rd _ _

theorem p57_c_on2_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 2 (8 * q) (8 * q + 2) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 2 = true := on2 (8 * q + 1) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q) 2 = true := on2 (8 * q) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 2) 2 = true := on2 (8 * q + 2) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on2_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 2 (8 * q + 1) (8 * q + 3) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 2 = true := on2 (8 * q + 2) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 1) 2 = true := on2 (8 * q + 1) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 2) 1 = true := on1 (8 * q + 2) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_on2_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 4) 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 2 (8 * q + 3) (8 * q + 5) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 2 = true := on2 (8 * q + 4) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 2 = true := on2 (8 * q + 5) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 4) 3 = true := on3 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on2_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 2 (8 * q + 4) (8 * q + 6) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 2 = true := on2 (8 * q + 5) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 4) 2 = true := on2 (8 * q + 4) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 2 = true := on2 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on2_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 2 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 2 (8 * q + 5) (8 * q + 7) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 2 = true := on2 (8 * q + 6) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 5) 2 = true := on2 (8 * q + 5) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 6) 1 = true := on1 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_of2_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 2 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 2 (8 * q + 2) (8 * q + 4) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 2 = false := of2 (8 * q + 3) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 2) 2 = true := on2 (8 * q + 2) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 4) 2 = true := on2 (8 * q + 4) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 3) 1 = true := on1 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd]
  exact p57_o_lrd _

theorem p57_c_of2_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 2 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 2 (8 * q + 6) (8 * q + 8) 1 3 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 2 = false := of2 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 2 = true := on2 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 8) 2 = true := on2 (8 * q + 8) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 7) 1 = true := on1 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd]
  exact p57_o_lrd _

theorem p57_c_on3_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 3 (-1) 1 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 3 = true := on3 0 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 3 = true := on3 1 (by omega) (by omega) (by omega)
  have hd : state 694 t 0 2 = true := on2 0 (by omega) (by omega) (by omega)
  rw [hc, hr, hd]
  exact p57_k_rd _ _

theorem p57_c_on3_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 3 (8 * q - 1) (8 * q + 1) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 3 = true := on3 (8 * q) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q - 1) 3 = true := on3 (8 * q - 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 1) 3 = true := on3 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on3_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 3 (8 * q) (8 * q + 2) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 3 = true := on3 (8 * q + 1) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q) 3 = true := on3 (8 * q) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 1) 2 = true := on2 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_on3_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 3 (8 * q + 2) (8 * q + 4) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 3 = true := on3 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 4) 3 = true := on3 (8 * q + 4) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 3) 4 = true := on4 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on3_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 4) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 3 (8 * q + 3) (8 * q + 5) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 3 = true := on3 (8 * q + 4) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 3 = true := on3 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 3 = true := on3 (8 * q + 5) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on3_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 3 (8 * q + 4) (8 * q + 6) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 3 = true := on3 (8 * q + 5) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 4) 3 = true := on3 (8 * q + 4) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 3 = true := on3 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on3_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 3 (8 * q + 5) (8 * q + 7) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 3 = true := on3 (8 * q + 6) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 5) 3 = true := on3 (8 * q + 5) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 7) 3 = true := on3 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on3_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 3 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 3 (8 * q + 6) (8 * q + 8) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 3 = true := on3 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 3 = true := on3 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 8) 3 = true := on3 (8 * q + 8) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_of3_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 3 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 3 (8 * q + 1) (8 * q + 3) 2 4 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 3 = false := of3 (8 * q + 2) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 1) 3 = true := on3 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 3) 3 = true := on3 (8 * q + 3) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 2) 2 = true := on2 (8 * q + 2) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd]
  exact p57_o_lrd _

theorem p57_c_on4_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 4 (8 * q - 1) (8 * q + 1) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 4 = true := on4 (8 * q) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q - 1) 4 = true := on4 (8 * q - 1) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q) 3 = true := on3 (8 * q) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_on4_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 4 (8 * q + 1) (8 * q + 3) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 4 = true := on4 (8 * q + 2) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 3) 4 = true := on4 (8 * q + 3) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 2) 5 = true := on5 (8 * q + 2) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on4_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 4 (8 * q + 2) (8 * q + 4) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 4 = true := on4 (8 * q + 3) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 2) 4 = true := on4 (8 * q + 2) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 4) 4 = true := on4 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on4_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 4) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 4 (8 * q + 3) (8 * q + 5) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 4 = true := on4 (8 * q + 4) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 4 = true := on4 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 4 = true := on4 (8 * q + 5) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on4_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 4 (8 * q + 4) (8 * q + 6) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 4 = true := on4 (8 * q + 5) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 4) 4 = true := on4 (8 * q + 4) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 4 = true := on4 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on4_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 4 (8 * q + 5) (8 * q + 7) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 4 = true := on4 (8 * q + 6) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 5) 4 = true := on4 (8 * q + 5) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 7) 4 = true := on4 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on4_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 4 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 4 (8 * q + 6) (8 * q + 8) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 4 = true := on4 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 4 = true := on4 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 8) 4 = true := on4 (8 * q + 8) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_of4_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 4 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 4 (8 * q) (8 * q + 2) 3 5 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 4 = false := of4 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 2) 4 = true := on4 (8 * q + 2) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 1) 3 = true := on3 (8 * q + 1) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 1) 5 = true := on5 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hr, hd, hu]
  exact p57_o_rdu _

theorem p57_c_on5_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 5 (8 * q) (8 * q + 2) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 5 = true := on5 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 2) 5 = true := on5 (8 * q + 2) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q + 1) 6 = true := on6 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on5_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 5 (8 * q + 1) (8 * q + 3) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 5 = true := on5 (8 * q + 2) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 1) 5 = true := on5 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 3) 5 = true := on5 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on5_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 5 (8 * q + 2) (8 * q + 4) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 5 = true := on5 (8 * q + 3) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 2) 5 = true := on5 (8 * q + 2) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 4) 5 = true := on5 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on5_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 4) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 5 (8 * q + 3) (8 * q + 5) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 5 = true := on5 (8 * q + 4) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 5 = true := on5 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 5 = true := on5 (8 * q + 5) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on5_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 5 (8 * q + 4) (8 * q + 6) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 5 = true := on5 (8 * q + 5) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 4) 5 = true := on5 (8 * q + 4) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 5 = true := on5 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on5_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 5 (8 * q + 5) (8 * q + 7) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 5 = true := on5 (8 * q + 6) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 5) 5 = true := on5 (8 * q + 5) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 7) 5 = true := on5 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on5_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 5 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 5 (8 * q + 6) (8 * q + 8) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 5 = true := on5 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 5 = true := on5 (8 * q + 6) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 7) 4 = true := on4 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_of5_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 5 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 5 (-1) 1 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 5 = false := of5 0 (by omega) (by omega) (by omega)
  have hl : state 694 t (-1) 5 = true := by
    rw [p57_symx]
    exact on5 1 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 5 = true := on5 1 (by omega) (by omega) (by omega)
  have hu : state 694 t 0 6 = true := on6 0 (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hu]
  exact p57_o_lru _

theorem p57_c_of5_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 5 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 5 (8 * q - 1) (8 * q + 1) 4 6 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 5 = false := of5 (8 * q) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q - 1) 5 = true := on5 (8 * q - 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 1) 5 = true := on5 (8 * q + 1) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q) 4 = true := on4 (8 * q) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd]
  exact p57_o_lrd _

theorem p57_c_on6_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 6 (-1) 1 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 6 = true := on6 0 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 6 = true := on6 1 (by omega) (by omega) (by omega)
  have hu : state 694 t 0 7 = true := on7 0 (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on6_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 6 (8 * q - 1) (8 * q + 1) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 6 = true := on6 (8 * q) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 1) 6 = true := on6 (8 * q + 1) (by omega) (by omega) (by omega)
  have hu : state 694 t (8 * q) 7 = true := on7 (8 * q) (by omega) (by omega) (by omega)
  rw [hc, hr, hu]
  exact p57_k_ru _ _

theorem p57_c_on6_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 6 (8 * q) (8 * q + 2) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 6 = true := on6 (8 * q + 1) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q) 6 = true := on6 (8 * q) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 2) 6 = true := on6 (8 * q + 2) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on6_2 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 2 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 2) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 2) 6 (8 * q + 1) (8 * q + 3) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 2) 6 = true := on6 (8 * q + 2) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 1) 6 = true := on6 (8 * q + 1) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 3) 6 = true := on6 (8 * q + 3) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on6_3 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 3 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 3) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 3) 6 (8 * q + 2) (8 * q + 4) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 3) 6 = true := on6 (8 * q + 3) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 2) 6 = true := on6 (8 * q + 2) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 4) 6 = true := on6 (8 * q + 4) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on6_4 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 4 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 4) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 4) 6 (8 * q + 3) (8 * q + 5) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 4) 6 = true := on6 (8 * q + 4) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 3) 6 = true := on6 (8 * q + 3) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 5) 6 = true := on6 (8 * q + 5) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on6_5 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 5 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 5) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 5) 6 (8 * q + 4) (8 * q + 6) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 5) 6 = true := on6 (8 * q + 5) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 4) 6 = true := on6 (8 * q + 4) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 6) 6 = true := on6 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hr]
  exact p57_k_lr _ _

theorem p57_c_on6_6 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 6 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 6) 6 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 6) 6 (8 * q + 5) (8 * q + 7) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 6) 6 = true := on6 (8 * q + 6) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 5) 6 = true := on6 (8 * q + 5) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 6) 5 = true := on5 (8 * q + 6) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_c_of6_7 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 7 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 7) 6 = false := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 7) 6 (8 * q + 6) (8 * q + 8) 5 7 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 7) 6 = false := of6 (8 * q + 7) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q + 6) 6 = true := on6 (8 * q + 6) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 8) 6 = true := on6 (8 * q + 8) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 7) 5 = true := on5 (8 * q + 7) (by omega) (by omega) (by omega)
  rw [hc, hl, hr, hd]
  exact p57_o_lrd _

theorem p57_c_on7_z (t : ℕ) (hI : p57_I t) (hx : (13 : ℤ) ≤ (t : ℤ)) :
    state 694 (t + 1) 0 7 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t 0 7 (-1) 1 6 8 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t 0 7 = true := on7 0 (by omega) (by omega) (by omega)
  have hr : state 694 t 1 7 = true := on7 1 (by omega) (by omega) (by omega)
  have hd : state 694 t 0 6 = true := on6 0 (by omega) (by omega) (by omega)
  rw [hc, hr, hd]
  exact p57_k_rd _ _

theorem p57_c_on7_0 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 < q) (hx : 8 * q + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q) 7 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q) 7 (8 * q - 1) (8 * q + 1) 6 8 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q) 7 = true := on7 (8 * q) (by omega) (by omega) (by omega)
  have hr : state 694 t (8 * q + 1) 7 = true := on7 (8 * q + 1) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q) 6 = true := on6 (8 * q) (by omega) (by omega) (by omega)
  rw [hc, hr, hd]
  exact p57_k_rd _ _

theorem p57_c_on7_1 (t : ℕ) (hI : p57_I t) (q : ℤ) (hq : 0 ≤ q) (hx : 8 * q + 1 + 13 ≤ (t : ℤ)) :
    state 694 (t + 1) (8 * q + 1) 7 = true := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo p57_P_on1 p57_P_of1 p57_P_on2 p57_P_of2 p57_P_on3 p57_P_of3 p57_P_on4 p57_P_of4 p57_P_on5 p57_P_of5 p57_P_on6 p57_P_of6 p57_P_on7 at hI
  obtain ⟨hT, on0, of0, ble, blo, on1, of1, on2, of2, on3, of3, on4, of4, on5, of5, on6, of6, on7⟩ := hI
  rw [p57_ev t (8 * q + 1) 7 (8 * q) (8 * q + 2) 6 8 (by omega) (by omega) (by omega) (by omega)]
  have hc : state 694 t (8 * q + 1) 7 = true := on7 (8 * q + 1) (by omega) (by omega) (by omega)
  have hl : state 694 t (8 * q) 7 = true := on7 (8 * q) (by omega) (by omega) (by omega)
  have hd : state 694 t (8 * q + 1) 6 = true := on6 (8 * q + 1) (by omega) (by omega) (by omega)
  rw [hc, hl, hd]
  exact p57_k_ld _ _

theorem p57_s_on0 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on0 (t + 1) := by
  unfold p57_P_on0
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_on0_z t hI (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on0_0 t hI q (by omega) (by omega)
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_on0_2 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_on0_3 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on0_6 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_on0_7 t hI q (by omega) (by omega)
  · exact p57_j_on0 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of0 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of0 (t + 1) := by
  unfold p57_P_of0
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_of0_1 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_of0_5 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_of0 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_ble (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_ble (t + 1) := by
  unfold p57_P_ble
  intro x h0 hx hc ht
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_ble_4 t hI q (by omega) (by omega) ht
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_ble (t + 1) hT1 (by omega) x (by omega) hx hc ht

theorem p57_s_blo (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_blo (t + 1) := by
  unfold p57_P_blo
  intro x h0 hx hc ht
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_blo_4 t hI q (by omega) (by omega) ht
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_blo (t + 1) hT1 (by omega) x (by omega) hx hc ht

theorem p57_s_on1 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on1 (t + 1) := by
  unfold p57_P_on1
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on1_0 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_on1_1 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_on1_2 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_on1_3 t hI q (by omega) (by omega)
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_on1_5 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on1_6 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_on1_7 t hI q (by omega) (by omega)
  · exact p57_j_on1 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of1 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of1 (t + 1) := by
  unfold p57_P_of1
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_of1_z t hI (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_of1_4 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_of1 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_on2 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on2 (t + 1) := by
  unfold p57_P_on2
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_on2_z t hI (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on2_0 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_on2_1 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_on2_2 t hI q (by omega) (by omega)
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_on2_4 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_on2_5 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on2_6 t hI q (by omega) (by omega)
    · exfalso
      omega
  · exact p57_j_on2 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of2 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of2 (t + 1) := by
  unfold p57_P_of2
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_of2_3 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_of2_7 t hI q (by omega) (by omega)
  · exact p57_j_of2 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_on3 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on3 (t + 1) := by
  unfold p57_P_on3
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_on3_z t hI (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on3_0 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_on3_1 t hI q (by omega) (by omega)
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_on3_3 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_on3_4 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_on3_5 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on3_6 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_on3_7 t hI q (by omega) (by omega)
  · exact p57_j_on3 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of3 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of3 (t + 1) := by
  unfold p57_P_of3
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_of3_2 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_of3 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_on4 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on4 (t + 1) := by
  unfold p57_P_on4
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on4_0 t hI q (by omega) (by omega)
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_on4_2 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_on4_3 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_on4_4 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_on4_5 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on4_6 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_on4_7 t hI q (by omega) (by omega)
  · exact p57_j_on4 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of4 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of4 (t + 1) := by
  unfold p57_P_of4
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_of4_1 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_of4 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_on5 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on5 (t + 1) := by
  unfold p57_P_on5
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_on5_1 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_on5_2 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_on5_3 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_on5_4 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_on5_5 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on5_6 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_on5_7 t hI q (by omega) (by omega)
  · exact p57_j_on5 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of5 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of5 (t + 1) := by
  unfold p57_P_of5
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_of5_z t hI (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_of5_0 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_of5 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_on6 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on6 (t + 1) := by
  unfold p57_P_on6
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_on6_z t hI (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on6_0 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_on6_1 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 2 := ⟨x / 8, by omega⟩
      exact p57_c_on6_2 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 3 := ⟨x / 8, by omega⟩
      exact p57_c_on6_3 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 4 := ⟨x / 8, by omega⟩
      exact p57_c_on6_4 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 5 := ⟨x / 8, by omega⟩
      exact p57_c_on6_5 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 6 := ⟨x / 8, by omega⟩
      exact p57_c_on6_6 t hI q (by omega) (by omega)
    · exfalso
      omega
  · exact p57_j_on6 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_of6 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_of6 (t + 1) := by
  unfold p57_P_of6
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 7 := ⟨x / 8, by omega⟩
      exact p57_c_of6_7 t hI q (by omega) (by omega)
  · exact p57_j_of6 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_s_on7 (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) (hT1 : p57_Tp (t + 1)) : p57_P_on7 (t + 1) := by
  unfold p57_P_on7
  intro x h0 hx hc
  rcases (show x + 13 ≤ (t : ℤ) ∨ (t : ℤ) < x + 13 by omega) with hi | hb
  · rcases (show x = 0 ∨ (0 < x ∧ x % 8 = 0) ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
        x % 8 = 6 ∨ x % 8 = 7 by omega) with h | h | h | h | h | h | h | h | h
    · subst h
      exact p57_c_on7_z t hI (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q := ⟨x / 8, by omega⟩
      exact p57_c_on7_0 t hI q (by omega) (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, x = 8 * q + 1 := ⟨x / 8, by omega⟩
      exact p57_c_on7_1 t hI q (by omega) (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · exact p57_j_on7 (t + 1) hT1 (by omega) x (by omega) hx hc

theorem p57_Istep (t : ℕ) (h15 : 15 ≤ t) (hI : p57_I t) : p57_I (t + 1) := by
  have hT1 : p57_Tp (t + 1) := p57_tipstep t (p57_I_tip t hI)
  unfold p57_I
  exact ⟨hT1, p57_s_on0 t h15 hI hT1, p57_s_of0 t h15 hI hT1, p57_s_ble t h15 hI hT1, p57_s_blo t h15 hI hT1, p57_s_on1 t h15 hI hT1, p57_s_of1 t h15 hI hT1, p57_s_on2 t h15 hI hT1, p57_s_of2 t h15 hI hT1, p57_s_on3 t h15 hI hT1, p57_s_of3 t h15 hI hT1, p57_s_on4 t h15 hI hT1, p57_s_of4 t h15 hI hT1, p57_s_on5 t h15 hI hT1, p57_s_of5 t h15 hI hT1, p57_s_on6 t h15 hI hT1, p57_s_of6 t h15 hI hT1, p57_s_on7 t h15 hI hT1⟩

theorem p57_b15 : ∀ i : ℕ, i < 14 → ∀ j : ℕ, j < 29 →
    p57_look 15 0x20000000e00000036000000c60000037600000df6000037760000cfe600037776000dfff60037f7f600cfc7e6037f77f60dddf77637f777f6cdcd6766dfdddfd8dddf7760dfddfd80cfc7e600dfdfd800dfff6000dddd8000cfe60000ddd80000df600000dd800000c6000000d8000000e00000008000 (((15 : ℕ) : ℤ) - (i : ℤ)) ((j : ℤ) - 14) = p57_T (15 % 16) (i : ℤ) ((j : ℤ) - 14) := by
  decide +kernel

theorem p57_I15 : p57_I 15 := by
  unfold p57_I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold p57_Tp
    intro i j hi
    by_cases hf : i < 0 ∨ i < j ∨ j < -i
    · rw [p57_Tfar _ i j hf, p57_far 15 (((15 : ℕ) : ℤ) - i) j (by omega)]
    · obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      obtain ⟨j', hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + 14 by omega)
      obtain rfl : j = (j' : ℤ) - 14 := by omega
      rw [p57_E15]
      exact p57_b15 i' (by omega) j' (by omega)
  · unfold p57_P_on0
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of0
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_ble
    intro x h0 hx hc ht
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_blo
    intro x h0 hx hc ht
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on1
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of1
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on2
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of2
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on3
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of3
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on4
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of4
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on5
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of5
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on6
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_of6
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel
  · unfold p57_P_on7
    intro x h0 hx hc
    have hx3 : x ≤ 3 := by omega
    rw [p57_E15]
    interval_cases x <;> first | (exfalso; omega) | decide +kernel

theorem p57_Iall (t : ℕ) (h : 15 ≤ t) : p57_I t := by
  induction t, h using Nat.le_induction with
  | base => exact p57_I15
  | succ n hn ih => exact p57_Istep n hn ih

/-- Behind the tip the axis has period 2 in time. -/
theorem p57_ax2 (t : ℕ) (hI : p57_I t) (hI2 : p57_I (t + 2)) (x : ℤ) (h0 : 0 ≤ x)
    (hx : x + 12 ≤ (t : ℤ)) : state 694 (t + 2) x 0 = state 694 t x 0 := by
  unfold p57_I p57_P_on0 p57_P_of0 p57_P_ble p57_P_blo at hI hI2
  obtain ⟨_, on0, of0, ble, blo, _⟩ := hI
  obtain ⟨_, on0', of0', ble', blo', _⟩ := hI2
  rcases (show (x % 4 = 2 ∨ x % 4 = 3 ∨ x % 8 = 0) ∨ x % 4 = 1 ∨ x % 8 = 4 by omega) with h | h | h
  · rw [on0 x h0 hx h, on0' x h0 (by omega) h]
  · rw [of0 x h0 hx h, of0' x h0 (by omega) h]
  · rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · rw [ble x h0 hx h ht, ble' x h0 (by omega) h (by omega)]
    · rw [blo x h0 hx h ht, blo' x h0 (by omega) h (by omega)]

theorem p57_a0 : a 0 = 1 := by
  unfold a digits
  simp only [p57_E0]
  decide +kernel
theorem p57_a1 : a 1 = 3 := by
  unfold a digits
  simp only [p57_E1]
  decide +kernel
theorem p57_a2 : a 2 = 5 := by
  unfold a digits
  simp only [p57_E2]
  decide +kernel
theorem p57_a3 : a 3 = 13 := by
  unfold a digits
  simp only [p57_E3]
  decide +kernel
theorem p57_a4 : a 4 = 21 := by
  unfold a digits
  simp only [p57_E4]
  decide +kernel
theorem p57_a5 : a 5 = 53 := by
  unfold a digits
  simp only [p57_E5]
  decide +kernel
theorem p57_a6 : a 6 = 93 := by
  unfold a digits
  simp only [p57_E6]
  decide +kernel
theorem p57_a7 : a 7 = 205 := by
  unfold a digits
  simp only [p57_E7]
  decide +kernel
theorem p57_a8 : a 8 = 349 := by
  unfold a digits
  simp only [p57_E8]
  decide +kernel
theorem p57_a9 : a 9 = 845 := by
  unfold a digits
  simp only [p57_E9]
  decide +kernel
theorem p57_a10 : a 10 = 1501 := by
  unfold a digits
  simp only [p57_E10]
  decide +kernel
theorem p57_a11 : a 11 = 3277 := by
  unfold a digits
  simp only [p57_E11]
  decide +kernel
theorem p57_a12 : a 12 = 5597 := by
  unfold a digits
  simp only [p57_E12]
  decide +kernel
theorem p57_a13 : a 13 = 13517 := by
  unfold a digits
  simp only [p57_E13]
  decide +kernel
theorem p57_a14 : a 14 = 24029 := by
  unfold a digits
  simp only [p57_E14]
  decide +kernel
theorem p57_a15 : a 15 = 52685 := by
  unfold a digits
  simp only [p57_E15]
  decide +kernel
theorem p57_a16 : a 16 = 89565 := by
  unfold a digits
  simp only [p57_E16]
  decide +kernel

theorem p57_refl (t : ℕ) :
    a t = ∑ d ∈ Finset.range (t + 1), ((state 694 t (d : ℤ) 0).toNat : ℤ) * 2 ^ d := by
  unfold a digits
  rw [← Finset.sum_range_reflect (fun d : ℕ => ((state 694 t (d : ℤ) 0).toNat : ℤ) * 2 ^ d) (t + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  show ((state 694 t ((i : ℤ) - (t : ℤ)) 0).toNat : ℤ) * 2 ^ (t - i)
    = ((state 694 t ((t + 1 - 1 - i : ℕ) : ℤ) 0).toNat : ℤ) * 2 ^ (t + 1 - 1 - i)
  rw [show t + 1 - 1 - i = t - i by omega, show (i : ℤ) - (t : ℤ) = -(((t - i : ℕ) : ℤ)) by omega, p57_symx]

/-- The last `n` cells (offsets `0 .. n-1` from the right edge), read off the tip table. -/
def p57_tl (n p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, ((p57_T p ((n : ℤ) - 1 - (k : ℤ)) 0).toNat : ℤ) * 2 ^ k

theorem p57_split (m n : ℕ) (hn : n ≤ 14) (hT : p57_Tp (m + n)) :
    a (m + n) = ∑ d ∈ Finset.range (m + 1), ((state 694 (m + n) (d : ℤ) 0).toNat : ℤ) * 2 ^ d
      + 2 ^ (m + 1) * p57_tl n ((m + n) % 16) := by
  rw [p57_refl]
  unfold p57_tl
  rw [show m + n + 1 = (m + 1) + n by omega, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have e1 : ((m + 1 + k : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) - ((n : ℤ) - 1 - (k : ℤ)) := by
    push_cast
    ring
  rw [e1, hT ((n : ℤ) - 1 - (k : ℤ)) 0 (by omega), pow_add]
  ring

def p57_D (p : ℕ) : ℤ := p57_tl 14 ((p + 2) % 16) - p57_tl 12 p

theorem p57_rec2 (m : ℕ) (h3 : 3 ≤ m) :
    a (m + 14) = a (m + 12) + 2 ^ (m + 1) * p57_D ((m + 12) % 16) := by
  have hI := p57_Iall (m + 12) (by omega)
  have hI2 := p57_Iall (m + 12 + 2) (by omega)
  have hh : ∑ d ∈ Finset.range (m + 1), ((state 694 (m + 14) (d : ℤ) 0).toNat : ℤ) * 2 ^ d
      = ∑ d ∈ Finset.range (m + 1), ((state 694 (m + 12) (d : ℤ) 0).toNat : ℤ) * 2 ^ d := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [p57_ax2 (m + 12) hI hI2 (i : ℤ) (by omega) (by omega)]
  have s1 := p57_split m 14 (by norm_num) (p57_I_tip _ hI2)
  have s2 := p57_split m 12 (by norm_num) (p57_I_tip _ hI)
  rw [hh] at s1
  rw [show (m + 14) % 16 = ((m + 12) % 16 + 2) % 16 by omega] at s1
  unfold p57_D
  rw [s1, s2]
  ring

theorem p57_Dv0 : p57_D 0 = 9216 := by decide +kernel
theorem p57_Dv1 : p57_D 1 = 9728 := by decide +kernel
theorem p57_Dv2 : p57_D 2 = 8192 := by decide +kernel
theorem p57_Dv3 : p57_D 3 = 10240 := by decide +kernel
theorem p57_Dv4 : p57_D 4 = 9216 := by decide +kernel
theorem p57_Dv5 : p57_D 5 = 9792 := by decide +kernel
theorem p57_Dv6 : p57_D 6 = 8192 := by decide +kernel
theorem p57_Dv7 : p57_D 7 = 10240 := by decide +kernel
theorem p57_Dv8 : p57_D 8 = 9216 := by decide +kernel
theorem p57_Dv9 : p57_D 9 = 9728 := by decide +kernel
theorem p57_Dv10 : p57_D 10 = 8192 := by decide +kernel
theorem p57_Dv11 : p57_D 11 = 10240 := by decide +kernel
theorem p57_Dv12 : p57_D 12 = 9216 := by decide +kernel
theorem p57_Dv13 : p57_D 13 = 9792 := by decide +kernel
theorem p57_Dv14 : p57_D 14 = 8192 := by decide +kernel
theorem p57_Dv15 : p57_D 15 = 10240 := by decide +kernel
theorem p57_Dper (p : ℕ) (hp : p < 16) : p57_D ((p + 8) % 16) = p57_D p := by
  interval_cases p
  · rw [show (0 + 8) % 16 = 8 from rfl, p57_Dv8, p57_Dv0]
  · rw [show (1 + 8) % 16 = 9 from rfl, p57_Dv9, p57_Dv1]
  · rw [show (2 + 8) % 16 = 10 from rfl, p57_Dv10, p57_Dv2]
  · rw [show (3 + 8) % 16 = 11 from rfl, p57_Dv11, p57_Dv3]
  · rw [show (4 + 8) % 16 = 12 from rfl, p57_Dv12, p57_Dv4]
  · rw [show (5 + 8) % 16 = 13 from rfl, p57_Dv13, p57_Dv5]
  · rw [show (6 + 8) % 16 = 14 from rfl, p57_Dv14, p57_Dv6]
  · rw [show (7 + 8) % 16 = 15 from rfl, p57_Dv15, p57_Dv7]
  · rw [show (8 + 8) % 16 = 0 from rfl, p57_Dv0, p57_Dv8]
  · rw [show (9 + 8) % 16 = 1 from rfl, p57_Dv1, p57_Dv9]
  · rw [show (10 + 8) % 16 = 2 from rfl, p57_Dv2, p57_Dv10]
  · rw [show (11 + 8) % 16 = 3 from rfl, p57_Dv3, p57_Dv11]
  · rw [show (12 + 8) % 16 = 4 from rfl, p57_Dv4, p57_Dv12]
  · rw [show (13 + 8) % 16 = 5 from rfl, p57_Dv5, p57_Dv13]
  · rw [show (14 + 8) % 16 = 6 from rfl, p57_Dv6, p57_Dv14]
  · rw [show (15 + 8) % 16 = 7 from rfl, p57_Dv7, p57_Dv15]

theorem p57_rec (n : ℕ) (hn : 15 < n) : a n = a (n - 2) + 256 * a (n - 8) - 256 * a (n - 10) := by
  rcases (show n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ 25 ≤ n by omega)
    with h | h | h | h | h | h | h | h | h | h
  · subst h
    show a 16 = a 14 + 256 * a 8 - 256 * a 6
    linarith [p57_a16, p57_a14, p57_a8, p57_a6]
  · subst h
    show a 17 = a 15 + 256 * a 9 - 256 * a 7
    have r : a 17 = a 15 + 16 * p57_D 15 := p57_rec2 3 (by norm_num)
    linarith [r, p57_Dv15, p57_a9, p57_a7]
  · subst h
    show a 18 = a 16 + 256 * a 10 - 256 * a 8
    have r : a 18 = a 16 + 32 * p57_D 0 := p57_rec2 4 (by norm_num)
    linarith [r, p57_Dv0, p57_a10, p57_a8]
  · subst h
    show a 19 = a 17 + 256 * a 11 - 256 * a 9
    have r : a 19 = a 17 + 64 * p57_D 1 := p57_rec2 5 (by norm_num)
    linarith [r, p57_Dv1, p57_a11, p57_a9]
  · subst h
    show a 20 = a 18 + 256 * a 12 - 256 * a 10
    have r : a 20 = a 18 + 128 * p57_D 2 := p57_rec2 6 (by norm_num)
    linarith [r, p57_Dv2, p57_a12, p57_a10]
  · subst h
    show a 21 = a 19 + 256 * a 13 - 256 * a 11
    have r : a 21 = a 19 + 256 * p57_D 3 := p57_rec2 7 (by norm_num)
    linarith [r, p57_Dv3, p57_a13, p57_a11]
  · subst h
    show a 22 = a 20 + 256 * a 14 - 256 * a 12
    have r : a 22 = a 20 + 512 * p57_D 4 := p57_rec2 8 (by norm_num)
    linarith [r, p57_Dv4, p57_a14, p57_a12]
  · subst h
    show a 23 = a 21 + 256 * a 15 - 256 * a 13
    have r : a 23 = a 21 + 1024 * p57_D 5 := p57_rec2 9 (by norm_num)
    linarith [r, p57_Dv5, p57_a15, p57_a13]
  · subst h
    show a 24 = a 22 + 256 * a 16 - 256 * a 14
    have r : a 24 = a 22 + 2048 * p57_D 6 := p57_rec2 10 (by norm_num)
    linarith [r, p57_Dv6, p57_a16, p57_a14]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 22 := ⟨n - 22, by omega⟩
    have r1 := p57_rec2 (m + 8) (by omega)
    have r2 := p57_rec2 m (by omega)
    have hd := p57_Dper ((m + 12) % 16) (Nat.mod_lt _ (by norm_num))
    rw [show (m + 8 + 12) % 16 = ((m + 12) % 16 + 8) % 16 by omega, show m + 8 + 14 = m + 22 by omega,
      show m + 8 + 12 = m + 20 by omega, show m + 8 + 1 = (m + 1) + 8 by omega, pow_add, hd] at r1
    rw [show m + 22 - 2 = m + 20 by omega, show m + 22 - 8 = m + 14 by omega, show m + 22 - 10 = m + 12 by omega]
    norm_num at r1
    linarith

theorem p57_h1 : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4) : ℤ⟦X⟧) =
    1 - X ^ 2 - C 256 * X ^ 8 + C 256 * X ^ 10 := by
  have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat C c).symm
  rw [← hC 256]
  ring
theorem p57_h2 : (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) =
    1 + C 3 * X ^ 1 + C 4 * X ^ 2 + C 10 * X ^ 3 + C 16 * X ^ 4 + C 40 * X ^ 5 + C 72 * X ^ 6 + C 152 * X ^ 7 - C 128 * X ^ 9 + C 128 * X ^ 10 - C 128 * X ^ 11 + C 256 * X ^ 15 := by
  have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat C c).symm
  rw [← hC 3, ← hC 4, ← hC 10, ← hC 16, ← hC 40, ← hC 72, ← hC 128, ← hC 152, ← hC 256]
  ring
theorem p57_g0 : coeff 0 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 0 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a0]
theorem p57_g1 : coeff 1 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 1 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a1]
theorem p57_g2 : coeff 2 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 2 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a2, p57_a0]
theorem p57_g3 : coeff 3 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 3 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a3, p57_a1]
theorem p57_g4 : coeff 4 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 4 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a4, p57_a2]
theorem p57_g5 : coeff 5 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 5 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a5, p57_a3]
theorem p57_g6 : coeff 6 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 6 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a6, p57_a4]
theorem p57_g7 : coeff 7 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 7 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a7, p57_a5]
theorem p57_g8 : coeff 8 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 8 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a8, p57_a6, p57_a0]
theorem p57_g9 : coeff 9 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 9 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a9, p57_a7, p57_a1]
theorem p57_g10 : coeff 10 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 10 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a10, p57_a8, p57_a2, p57_a0]
theorem p57_g11 : coeff 11 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 11 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a11, p57_a9, p57_a3, p57_a1]
theorem p57_g12 : coeff 12 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 12 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a12, p57_a10, p57_a4, p57_a2]
theorem p57_g13 : coeff 13 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 13 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a13, p57_a11, p57_a5, p57_a3]
theorem p57_g14 : coeff 14 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 14 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a14, p57_a12, p57_a6, p57_a4]
theorem p57_g15 : coeff 15 (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff 15 (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  simp [p57_a15, p57_a13, p57_a7, p57_a5]
theorem p57_gbig (n : ℕ) (h : 16 ≤ n) : coeff n (mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4))) =
    coeff n (1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6 + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15 : ℤ⟦X⟧) := by
  rw [p57_h1, p57_h2, mul_add, mul_sub, mul_sub, mul_one,
    mul_left_comm (mk a) (C 256) (X ^ 8), mul_left_comm (mk a) (C 256) (X ^ 10)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
    coeff_mk]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
  have hr := p57_rec (m + 16) (by omega)
  have e1 : m + 16 - 2 = m + 14 := by omega
  have e2 : m + 16 - 8 = m + 8 := by omega
  have e3 : m + 16 - 10 = m + 6 := by omega
  simp only [e1, e2, e3] at hr ⊢
  simp
  linarith

end A283646Corrected

open OMA.S_oeis_a283646 A283646Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283646.main := by
  refine ⟨?_, fun n hn => p57_rec n hn⟩
  ext n
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n
    · exact p57_g0
    · exact p57_g1
    · exact p57_g2
    · exact p57_g3
    · exact p57_g4
    · exact p57_g5
    · exact p57_g6
    · exact p57_g7
    · exact p57_g8
    · exact p57_g9
    · exact p57_g10
    · exact p57_g11
    · exact p57_g12
    · exact p57_g13
    · exact p57_g14
    · exact p57_g15
  · exact p57_gbig n h

