import Mathlib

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

def swap12 (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap (⟨1, lt_of_lt_of_le (by decide : (1 : ℕ) < 3) hn⟩ : Fin n)
    (⟨2, lt_of_lt_of_le (by decide : (2 : ℕ) < 3) hn⟩ : Fin n)
