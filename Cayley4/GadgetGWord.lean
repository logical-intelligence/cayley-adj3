import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Word
import Cayley4.GadgetGWordNat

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

noncomputable def GadgetGWord (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) : Adj3Word n := by
  classical
  letI : NeZero (n - 2) := ⟨by omega⟩
  exact (GadgetGWordNat n hn5 s).map (fun j => Fin.ofNat' (n - 2) j)
