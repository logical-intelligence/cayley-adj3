import Mathlib
import Cayley4.posOf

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

def tail2State (n : ℕ) (hn2 : 2 ≤ n) (π : Equiv.Perm (Fin n)) : Fin n × Fin n :=
  (posOf n π (⟨n - 2, by omega⟩ : Fin n), posOf n π (⟨n - 1, by omega⟩ : Fin n))
