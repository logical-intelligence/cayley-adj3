import Mathlib
import Cayley4.gadgetIdx
import Cayley4.gadgetIdxVal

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

theorem gadgetIdx_ge_two (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) (j : Fin n) (hj : j.1 < n - 2) :
  2 ≤ (gadgetIdx n hn5 s j hj).1 := by
    simp [gadgetIdx]
    by_cases hjs : j.1 = s.1
    · simp [gadgetIdxVal, hjs]
    · by_cases hjs1 : j.1 = s.1 + 1
      · simp [gadgetIdxVal, hjs, hjs1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · simp [gadgetIdxVal, hjs, hjs1]
