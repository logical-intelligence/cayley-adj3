import Mathlib
import Cayley4.adj3Pos2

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

theorem adj3Pos2_lastStep (n : ℕ) (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) :
  adj3Pos2 n hn3 (⟨n - 3, by omega⟩ : Fin (n - 2)) = (⟨n - 1, by omega⟩ : Fin n) := by
    ext
    simp [adj3Pos2]
    omega
  
