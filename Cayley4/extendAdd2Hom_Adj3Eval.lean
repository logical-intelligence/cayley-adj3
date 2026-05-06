import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendAdd2Hom
import Cayley4.extendAdd2Hom_adj3Perm
import Cayley4.shiftIdxAdd2
import Cayley4.shiftWordAdd2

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

theorem extendAdd2Hom_Adj3Eval (n : ℕ) (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (hn3' : 3 ≤ (n - 2)) (w : Adj3Word (n - 2)) :
  extendAdd2Hom n (Adj3Eval (n - 2) hn3' w) = Adj3Eval n hn3 (shiftWordAdd2 n w) := by
    classical
    induction w with
    | nil =>
        rw [Adj3Eval_nil (n := n - 2) (hn3 := hn3')]
        -- simplify shifted empty word
        rw [show shiftWordAdd2 n ([] : Adj3Word (n - 2)) = ([] : Adj3Word n) by rfl]
        rw [Adj3Eval_nil (n := n) (hn3 := hn3)]
        simp
    | cons i w ih =>
        rw [Adj3Eval_cons (n := n - 2) (hn := hn3') (i := i) (w := w)]
        rw [map_mul]
        rw [extendAdd2Hom_adj3Perm (n := n) (hn5 := hn5) (hn3 := hn3) (hn3' := hn3') (i := i)]
        rw [ih]
        -- turn RHS into the same product using the cons rule
        simpa [shiftWordAdd2] using
          (Adj3Eval_cons (n := n) (hn := hn3) (i := shiftIdxAdd2 n i) (w := shiftWordAdd2 n w)).symm
