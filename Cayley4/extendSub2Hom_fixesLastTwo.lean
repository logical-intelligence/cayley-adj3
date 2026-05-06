import Mathlib
import Cayley4.FixesLastTwo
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

theorem extendSub2Hom_fixesLastTwo (n : ℕ) (π : Equiv.Perm (Fin (n - 2))) : FixesLastTwo n (extendSub2Hom n π) := by
    classical
    dsimp [FixesLastTwo]
    intro j hj
    have hnot : ¬ ((j : ℕ) < n - 2) := Nat.not_lt_of_ge hj
    -- reduce `extendSub2Hom` and use that `ofSubtype` is the identity outside the subtype
    simp [extendSub2Hom, hnot, Equiv.Perm.ofSubtype_apply_of_not_mem]
