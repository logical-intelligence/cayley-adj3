import Mathlib
import Cayley4.flatMapPairsActionVal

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

theorem flatMapPairsActionVal_eq_add2_of_mem (start len t : ℕ)
  (h : start - 1 ≤ t ∧ t < start + 2 * len - 1) :
  flatMapPairsActionVal start len t = t + 2 := by
    have htne1 : t ≠ start + 2 * len := by
      have htlt : t < start + 2 * len := by
        exact lt_of_lt_of_le h.2 (Nat.sub_le (start + 2 * len) 1)
      exact ne_of_lt htlt
    have htne2 : t ≠ start + 2 * len - 1 := by
      exact ne_of_lt h.2
    simp [flatMapPairsActionVal, htne1, htne2, h]
