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

theorem Adj3Eval_last2_apply_n3 (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 5, by omega⟩ : Fin n) := by
    classical
    dsimp
    set i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2)) with hi0
    set i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2)) with hi1
    -- expand Adj3Eval on the 2-element list
    rw [Adj3Eval_cons (n := n) (hn := hn3) (i := i1) (w := [i0])]
    rw [Adj3Eval_singleton (n := n) (hn := hn3) (i := i0)]
    -- compute inner application of the rightmost permutation
    have h_i0 : adj3Perm n hn3 i0 (⟨n - 3, by omega⟩ : Fin n) = (⟨n - 5, by omega⟩ : Fin n) := by
      have hpos2 : adj3Pos2 n hn3 i0 = (⟨n - 3, by omega⟩ : Fin n) := by
        simpa [i0] using (adj3Pos2_at_n5 (n := n) hn6 hn3)
      have hpos0 : adj3Pos0 n hn3 i0 = (⟨n - 5, by omega⟩ : Fin n) := by
        simpa [i0] using (adj3Pos0_at_n5 (n := n) hn6 hn3)
      simpa [hpos2, hpos0] using (adj3Perm_apply_pos2 (n := n) (hn := hn3) (i := i0))
    -- show the left permutation fixes that point
    have hn5 : 5 ≤ n := le_trans (by decide : 5 ≤ 6) hn6
    have hpos0_i1 : adj3Pos0 n hn3 i1 = (⟨n - 4, by omega⟩ : Fin n) := by
      simpa [i1] using (adj3Pos0_swapStep (n := n) hn5 hn3)
    have hpos1_i1 : adj3Pos1 n hn3 i1 = (⟨n - 3, by omega⟩ : Fin n) := by
      simpa [i1] using (adj3Pos1_swapStep (n := n) hn5 hn3)
    have hpos2_i1 : adj3Pos2 n hn3 i1 = (⟨n - 2, by omega⟩ : Fin n) := by
      simpa [i1] using (adj3Pos2_swapStep (n := n) hn5 hn3)
    have hj0 : (⟨n - 5, by omega⟩ : Fin n) ≠ adj3Pos0 n hn3 i1 := by
      intro h
      have h' : (⟨n - 5, by omega⟩ : Fin n) = (⟨n - 4, by omega⟩ : Fin n) := by
        simpa [hpos0_i1] using h
      have : n - 5 = n - 4 := congrArg Fin.val h'
      omega
    have hj1 : (⟨n - 5, by omega⟩ : Fin n) ≠ adj3Pos1 n hn3 i1 := by
      intro h
      have h' : (⟨n - 5, by omega⟩ : Fin n) = (⟨n - 3, by omega⟩ : Fin n) := by
        simpa [hpos1_i1] using h
      have : n - 5 = n - 3 := congrArg Fin.val h'
      omega
    have hj2 : (⟨n - 5, by omega⟩ : Fin n) ≠ adj3Pos2 n hn3 i1 := by
      intro h
      have h' : (⟨n - 5, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
        simpa [hpos2_i1] using h
      have : n - 5 = n - 2 := congrArg Fin.val h'
      omega
    have h_i1 : adj3Perm n hn3 i1 (⟨n - 5, by omega⟩ : Fin n) = (⟨n - 5, by omega⟩ : Fin n) := by
      simpa using
        (adj3Perm_apply_of_ne (n := n) (hn := hn3) (i := i1) (j := (⟨n - 5, by omega⟩ : Fin n)) hj0 hj1 hj2)
    -- finish by evaluating the product: (σ * τ) x = σ (τ x)
    simpa [Equiv.Perm.mul_apply, h_i0, h_i1]
    
