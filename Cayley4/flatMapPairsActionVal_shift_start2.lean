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

theorem flatMapPairsActionVal_shift_start2 (start len t : ℕ) (hstart : 1 ≤ start) :
  flatMapPairsActionVal (start + 2) len t =
    (if t = start + 2 * Nat.succ len then start + 2
     else if t = start + 2 * Nat.succ len - 1 then start + 1
     else if start + 1 ≤ t ∧ t < start + 2 * Nat.succ len - 1 then t + 2
     else t) := by
    unfold flatMapPairsActionVal
    have hA : start + 2 * (len + 1) = (start + 2) + 2 * len := by
      omega
    have hB : (start + 2) - 1 = start + 1 := by
      omega
    -- normalize the right-hand side to match the unfolded left-hand side
    simp [Nat.succ_eq_add_one, hA, hB]
