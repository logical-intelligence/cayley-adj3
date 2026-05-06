import Mathlib
import Cayley4.sub4_add_one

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

theorem swapStep_i0_val_add_one (n : ℕ) (hn6 : 6 ≤ n) :
  ((⟨n - 4, by omega⟩ : Fin (n - 2)).1 + 1) = n - 3 := by
    have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 6) hn6
    simpa using (sub4_add_one n hn4)
  
