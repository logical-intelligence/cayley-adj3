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
import Cayley4.adj3Pos0_swapStep
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_at_n5
import Cayley4.adj3Pos1_swapStep
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_at_n5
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

theorem Adj3Eval_last2_apply_n5 (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) (⟨n - 5, by omega⟩ : Fin n) = (⟨n - 3, by omega⟩ : Fin n) := by
    classical
    have hn5 : 5 ≤ n := le_trans (by decide : 5 ≤ 6) hn6
    dsimp
    set i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2)) with hi0
    set i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2)) with hi1
    set x5 : Fin n := (⟨n - 5, by omega⟩ : Fin n) with hx5
    set x4 : Fin n := (⟨n - 4, by omega⟩ : Fin n) with hx4
    set x3 : Fin n := (⟨n - 3, by omega⟩ : Fin n) with hx3
    -- expand the evaluation of the word [i1,i0]
    simp [Adj3Eval_cons, Adj3Eval_nil]
    have hx5_pos0 : x5 = adj3Pos0 n hn3 i0 := by
      simpa [x5, i0] using (adj3Pos0_at_n5 (n := n) (hn6 := hn6) (hn3 := hn3)).symm
    have hpos1_i0 : adj3Pos1 n hn3 i0 = x4 := by
      simpa [x4, i0] using (adj3Pos1_at_n5 (n := n) (hn6 := hn6) (hn3 := hn3))
    have h0 : adj3Perm n hn3 i0 x5 = x4 := by
      calc
        adj3Perm n hn3 i0 x5 = adj3Perm n hn3 i0 (adj3Pos0 n hn3 i0) := by
          rw [hx5_pos0]
        _ = adj3Pos1 n hn3 i0 := by
          simpa using (adj3Perm_apply_pos0 n hn3 i0)
        _ = x4 := by
          simpa using hpos1_i0
    have hx4_pos0 : x4 = adj3Pos0 n hn3 i1 := by
      simpa [x4, i1] using
        (adj3Pos0_swapStep (n := n) (hn5 := hn5) (hn3 := hn3)).symm
    have hpos1_i1 : adj3Pos1 n hn3 i1 = x3 := by
      simpa [x3, i1] using (adj3Pos1_swapStep (n := n) (hn5 := hn5) (hn3 := hn3))
    have h1 : adj3Perm n hn3 i1 x4 = x3 := by
      calc
        adj3Perm n hn3 i1 x4 = adj3Perm n hn3 i1 (adj3Pos0 n hn3 i1) := by
          rw [hx4_pos0]
        _ = adj3Pos1 n hn3 i1 := by
          simpa using (adj3Perm_apply_pos0 n hn3 i1)
        _ = x3 := by
          simpa using hpos1_i1
    rw [h0]
    exact h1
