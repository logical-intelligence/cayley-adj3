import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_last2m1_apply_n2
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

theorem Adj3Eval_last2m1_symm_apply_n2 (n : ℕ) (hn7 : 7 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 6, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]).symm (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
    classical
    -- zeta-reduce the `let`-bindings in the goal
    simp
    -- set convenient names
    let g : Equiv.Perm (Fin n) :=
      Adj3Eval n hn3
        [ (⟨n - 5, by omega⟩ : Fin (n - 2)), (⟨n - 6, by omega⟩ : Fin (n - 2)) ]
    let x : Fin n := (⟨n - 2, by omega⟩ : Fin n)
    have hx : g x = x := by
      simpa [g, x] using (Adj3Eval_last2m1_apply_n2 n hn7 hn3)
    have hx' : x = g.symm x := (Equiv.apply_eq_iff_eq_symm_apply g).1 hx
    simpa [g, x] using hx'.symm
