import Mathlib
import Cayley4.ceilHalf
import Cayley4.leftInvCount
import Cayley4.leftInvCount_revPerm
import Cayley4.potential
import Cayley4.sum_range_ceilHalf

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

open scoped BigOperators

theorem potential_revPerm (n : ℕ) : potential n (Fin.revPerm : Equiv.Perm (Fin n)) = n^2 / 4 := by
    classical
    unfold potential
    simp [leftInvCount_revPerm]
    simpa [Fin.sum_univ_eq_sum_range] using (sum_range_ceilHalf n)
