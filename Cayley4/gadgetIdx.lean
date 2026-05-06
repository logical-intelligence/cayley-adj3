import Mathlib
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

def gadgetIdx (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) (j : Fin n) (hj : j.1 < n - 2) : Fin n := by
  refine ⟨gadgetIdxVal s.1 j.1, ?_⟩
  unfold gadgetIdxVal
  by_cases hjs : j.1 = s.1
  · have hs3 : s.1 + 3 < n := by omega
    simpa [hjs] using hs3
  · by_cases hjs1 : j.1 = s.1 + 1
    · have hs2 : s.1 + 2 < n := by omega
      simpa [hjs, hjs1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs2
    · -- simplify the `if` and use `hj : j < n-2`
      have : j.1 + 2 < n := by omega
      simpa [hjs, hjs1] using this
