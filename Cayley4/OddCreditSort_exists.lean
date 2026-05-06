import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.D
import Cayley4.D'
import Cayley4.SortPair_exists
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.adjSwap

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

theorem OddCreditSort_exists (n : ℕ) (hn3 : 3 ≤ n) (τ : Equiv.Perm (Fin n)) (hodd : τ ∉ alternatingGroup (Fin n)) :
  ∃ α β : Adj3Word n, ∃ s : Fin (n - 1),
    τ * Adj3Eval n hn3 α * adjSwap n (by omega) s * Adj3Eval n hn3 β = 1 ∧
    α.length + β.length ≤ D' n := by
    simpa using (SortPair_exists n hn3).2 τ hodd
  
