import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_lastStep
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_swapStep
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_lastStep
import Cayley4.adj3Pos2_swapStep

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

theorem Adj3Eval_penultimate_apply_last (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 3, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i0, i1]) (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 3, by omega⟩ : Fin n) := by
    classical
    have hn5 : 5 ≤ n := le_trans (by decide : 5 ≤ 6) hn6
  
    -- abbreviations for readability
    let i0 : Fin (n - 2) := (⟨n - 3, by omega⟩ : Fin (n - 2))
    let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
    let x : Fin n := (⟨n - 1, by omega⟩ : Fin n)
  
    -- unfold lets from the statement and our local lets
    simp (config := {zeta := true}) [i0, i1, x]
  
    -- show the second generator fixes x
    have hx1 : adj3Perm n hn3 (⟨n - 4, by omega⟩ : Fin (n - 2)) (⟨n - 1, by omega⟩ : Fin n)
        = (⟨n - 1, by omega⟩ : Fin n) := by
      have hj0 : (⟨n - 1, by omega⟩ : Fin n)
          ≠ adj3Pos0 n hn3 (⟨n - 4, by omega⟩ : Fin (n - 2)) := by
        intro h
        have hv : (n - 1) = (n - 4) := by
          simpa [adj3Pos0] using congrArg Fin.val h
        omega
      have hj1 : (⟨n - 1, by omega⟩ : Fin n)
          ≠ adj3Pos1 n hn3 (⟨n - 4, by omega⟩ : Fin (n - 2)) := by
        intro h
        have hv : (n - 1) = (n - 3) := by
          simpa [adj3Pos1_swapStep n hn5 hn3] using congrArg Fin.val h
        omega
      have hj2 : (⟨n - 1, by omega⟩ : Fin n)
          ≠ adj3Pos2 n hn3 (⟨n - 4, by omega⟩ : Fin (n - 2)) := by
        intro h
        have hv : (n - 1) = (n - 2) := by
          simpa [adj3Pos2_swapStep n hn5 hn3] using congrArg Fin.val h
        omega
      simpa using
        (adj3Perm_apply_of_ne n hn3 (⟨n - 4, by omega⟩ : Fin (n - 2)) (⟨n - 1, by omega⟩ : Fin n) hj0 hj1 hj2)
  
    -- now compute the first generator on x
    have hpos2 : adj3Pos2 n hn3 (⟨n - 3, by omega⟩ : Fin (n - 2)) = (⟨n - 1, by omega⟩ : Fin n) := by
      simpa using adj3Pos2_lastStep n hn5 hn3
    have hpos0 : adj3Pos0 n hn3 (⟨n - 3, by omega⟩ : Fin (n - 2)) = (⟨n - 3, by omega⟩ : Fin n) := by
      simpa using adj3Pos0_lastStep n hn5 hn3
  
    -- expand Adj3Eval on the 2-list and evaluate
    rw [Adj3Eval_cons (n := n) (hn := hn3) (i := (⟨n - 3, by omega⟩ : Fin (n - 2))) (w := [(⟨n - 4, by omega⟩ : Fin (n - 2))])]
    rw [Adj3Eval_singleton (n := n) (hn := hn3) (i := (⟨n - 4, by omega⟩ : Fin (n - 2)))]
  
    -- evaluate the product at x
    simp [Equiv.Perm.mul_apply, hx1]
    -- rewrite x as the pos2 point and use the explicit action
    rw [← hpos2]
    simpa [hpos0] using (adj3Perm_apply_pos2 n hn3 (⟨n - 3, by omega⟩ : Fin (n - 2)))
