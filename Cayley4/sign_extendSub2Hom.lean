import Mathlib
import Cayley4.extendSub2Hom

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

theorem sign_extendSub2Hom (n : ℕ) (π : Equiv.Perm (Fin (n - 2))) : Equiv.Perm.sign (extendSub2Hom n π) = Equiv.Perm.sign π := by
    classical
    simp [extendSub2Hom, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
