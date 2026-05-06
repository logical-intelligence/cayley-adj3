import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_last2_apply_n5
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2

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

theorem Adj3Eval_last2_symm_apply_n3 (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]).symm (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 5, by omega⟩ : Fin n) := by
    classical
    -- Unfold the `let`-bindings in the statement.
    dsimp
    -- Reduce to the forward-evaluation statement using `symm_apply_eq`.
    refine ((Adj3Eval n hn3 [
        (⟨n - 4, by omega⟩ : Fin (n - 2)),
        (⟨n - 5, by omega⟩ : Fin (n - 2))
      ]).symm_apply_eq).2 ?_
    -- The needed equation is exactly the symmetric form of the axiom.
    simpa using (Adj3Eval_last2_apply_n5 (n := n) (hn6 := hn6) (hn3 := hn3)).symm
