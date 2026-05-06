import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.FixesLastTwo
import Cayley4.FixesLastTwo_iff_lastTwo
import Cayley4.FixesLastTwo_of_tail2State_eq_target
import Cayley4.Tail2Eval
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.posOf
import Cayley4.posOf_eq_iff
import Cayley4.posOf_mul
import Cayley4.tail2State
import Cayley4.tail2State_mul_Adj3Eval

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

theorem FixesLastTwo_mul_of_Tail2Eval_eq_target (n : ℕ) (hn3 : 3 ≤ n) (π : Equiv.Perm (Fin n)) (w : Adj3Word n)
  (hw : Tail2Eval n hn3 w (tail2State n (by omega) π).1 (tail2State n (by omega) π).2 = Tail2Target3 n hn3) :
  FixesLastTwo n (π * Adj3Eval n hn3 w) := by
    classical
    have htail :
        tail2State n (by omega) (π * Adj3Eval n hn3 w) = Tail2Target3 n hn3 := by
      calc
        tail2State n (by omega) (π * Adj3Eval n hn3 w)
            = Tail2Eval n hn3 w (tail2State n (by omega) π).1 (tail2State n (by omega) π).2 := by
                simpa using
                  (tail2State_mul_Adj3Eval n (by omega) hn3 π w)
        _ = Tail2Target3 n hn3 := by
            simpa using hw
    exact FixesLastTwo_of_tail2State_eq_target n hn3 (π * Adj3Eval n hn3 w) htail
  
