import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_at_n5
import Cayley4.adj3Pos0_at_n6
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_at_n5
import Cayley4.adj3Pos1_at_n6
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_at_n5
import Cayley4.adj3Pos2_at_n6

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

theorem Adj3Eval_last2m1_apply_n5 (n : ℕ) (hn7 : 7 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 6, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) (⟨n - 5, by omega⟩ : Fin n) = (⟨n - 3, by omega⟩ : Fin n) := by
    classical
    have hn6 : 6 ≤ n := le_trans (by decide : 6 ≤ 7) hn7
    dsimp
    -- expand Adj3Eval on the 2-element list
    simp [Adj3Eval_cons, Adj3Eval_singleton, Adj3Eval_nil, Equiv.Perm.mul_apply]
    have hinner :
        adj3Perm n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2)) (⟨n - 5, by omega⟩ : Fin n)
          = (⟨n - 4, by omega⟩ : Fin n) := by
      calc
        adj3Perm n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2)) (⟨n - 5, by omega⟩ : Fin n)
            = adj3Perm n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2))
                (adj3Pos1 n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2))) := by
              rw [adj3Pos1_at_n6 n hn6 hn3]
        _ = adj3Pos2 n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2)) := by
              simpa using
                (adj3Perm_apply_pos1 n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2)))
        _ = (⟨n - 4, by omega⟩ : Fin n) := by
              simpa using (adj3Pos2_at_n6 n hn6 hn3)
    have houter :
        adj3Perm n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)) (⟨n - 4, by omega⟩ : Fin n)
          = (⟨n - 3, by omega⟩ : Fin n) := by
      calc
        adj3Perm n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)) (⟨n - 4, by omega⟩ : Fin n)
            = adj3Perm n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2))
                (adj3Pos1 n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2))) := by
              rw [adj3Pos1_at_n5 n hn6 hn3]
        _ = adj3Pos2 n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)) := by
              simpa using
                (adj3Perm_apply_pos1 n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)))
        _ = (⟨n - 3, by omega⟩ : Fin n) := by
              simpa using (adj3Pos2_at_n5 n hn6 hn3)
    -- apply the two computed actions
    rw [hinner]
    exact houter
  
