import Mathlib

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.induction false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.style.commandStart false
set_option linter.deprecated false
set_option linter.style.cdot false
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.nativeDecide false
set_option linter.style.setOption false
set_option linter.style.nameCheck false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedRCasesPattern false

theorem gadget_len1_eq_c (c : ℕ) (hcOdd : Odd c) :
  let len1 : ℕ := (c - 1) / 2
  1 + 2 * len1 = c := by
    dsimp
    have hOdd1 : Odd (1 : ℕ) := by decide
    have hEven : Even (c - 1) := Nat.Odd.sub_odd hcOdd hOdd1
    have htwo : 2 * ((c - 1) / 2) = c - 1 := Nat.two_mul_div_two_of_even hEven
    have hc1 : 1 ≤ c := by
      -- `Odd.pos` gives `0 < c`
      simpa using (Nat.succ_le_iff.2 hcOdd.pos)
    calc
      1 + 2 * ((c - 1) / 2) = 1 + (c - 1) := by
        rw [htwo]
      _ = (c - 1) + 1 := by
        ac_rfl
      _ = c := by
        simpa using (Nat.sub_add_cancel hc1)
  
