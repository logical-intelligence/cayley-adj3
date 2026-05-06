import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.mul_Adj3Eval_penultimate_apply_last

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

theorem penultimate_step_makes_last_big (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n) (σ : Equiv.Perm (Fin n))
  (hbig3 :
    σ (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) ∨
    σ (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n)) :
  let i0 : Fin (n - 2) := (⟨n - 3, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (σ * Adj3Eval n hn3 [i0, i1]) (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) ∨
  (σ * Adj3Eval n hn3 [i0, i1]) (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
    classical
    simpa [mul_Adj3Eval_penultimate_apply_last (n := n) (hn6 := hn6) (hn3 := hn3) (σ := σ)] using hbig3
  
