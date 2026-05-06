import Mathlib
import Cayley4.Adj3Word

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

theorem Adj3Word.length_add_if_decide_pos_le_of_eq (n : ℕ) (w : Adj3Word n) (s t : ℕ) (h : w.length + s = t) :
  w.length + (if decide (0 < s) then 1 else 0) ≤ t := by
    by_cases hs : 0 < s
    · have hs1 : 1 ≤ s := (Nat.succ_le_iff).2 hs
      have hle : w.length + 1 ≤ w.length + s := Nat.add_le_add_left hs1 w.length
      have : w.length + 1 ≤ t := le_trans hle (le_of_eq h)
      simpa [hs] using this
    · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
      have ht : w.length = t := by
        simpa [hs0] using h
      simpa [hs] using (le_of_eq ht)
