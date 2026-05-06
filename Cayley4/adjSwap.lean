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

def adjSwap (n : ℕ) (hn2 : 2 ≤ n) (s : Fin (n - 1)) : Equiv.Perm (Fin n) := by
  classical
  refine Equiv.swap (⟨s.1, ?_⟩ : Fin n) (⟨s.1 + 1, ?_⟩ : Fin n)
  · exact lt_trans s.isLt (by omega)
  · have hs : s.1 < n - 1 := s.isLt
    omega
