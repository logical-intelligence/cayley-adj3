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

theorem Adj3Eval_last2m1_apply_n4 (n : ℕ) (hn7 : 7 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 6, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) (⟨n - 4, by omega⟩ : Fin n) = (⟨n - 6, by omega⟩ : Fin n) := by
    classical
    dsimp
    have hn6 : 6 ≤ n := le_trans (by decide : 6 ≤ 7) hn7
    set i0 : Fin (n - 2) := (⟨n - 6, by omega⟩ : Fin (n - 2)) with hi0
    set i1 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2)) with hi1
    set x : Fin n := (⟨n - 4, by omega⟩ : Fin n) with hx
    set y : Fin n := (⟨n - 6, by omega⟩ : Fin n) with hy
  
    -- expand Adj3Eval on the two-element list
    rw [Adj3Eval_cons n hn3 i1 [i0]]
    rw [Adj3Eval_singleton n hn3 i0]
    -- evaluate product of permutations
    rw [Equiv.Perm.mul_apply]
  
    have hpos2_i0 : adj3Pos2 n hn3 i0 = x := by
      -- use the rewrite lemma at n-6
      have h' : adj3Pos2 n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2)) = (⟨n - 4, by omega⟩ : Fin n) :=
        adj3Pos2_at_n6 n hn6 hn3
      simpa [hi0, hx] using h'
  
    have hpos0_i0 : adj3Pos0 n hn3 i0 = y := by
      have h' : adj3Pos0 n hn3 (⟨n - 6, by omega⟩ : Fin (n - 2)) = (⟨n - 6, by omega⟩ : Fin n) :=
        adj3Pos0_at_n6 n hn6 hn3
      simpa [hi0, hy] using h'
  
    have hy0 : adj3Perm n hn3 i0 x = y := by
      -- x is the third position for i0
      rw [← hpos2_i0]
      rw [adj3Perm_apply_pos2 n hn3 i0]
      simpa [hpos0_i0]
  
    -- now apply the second permutation, which fixes y
    rw [hy0]
  
    have hpos0_i1 : adj3Pos0 n hn3 i1 = (⟨n - 5, by omega⟩ : Fin n) := by
      have h' : adj3Pos0 n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)) = (⟨n - 5, by omega⟩ : Fin n) :=
        adj3Pos0_at_n5 n hn6 hn3
      simpa [hi1] using h'
  
    have hpos1_i1 : adj3Pos1 n hn3 i1 = (⟨n - 4, by omega⟩ : Fin n) := by
      have h' : adj3Pos1 n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)) = (⟨n - 4, by omega⟩ : Fin n) :=
        adj3Pos1_at_n5 n hn6 hn3
      simpa [hi1] using h'
  
    have hpos2_i1 : adj3Pos2 n hn3 i1 = (⟨n - 3, by omega⟩ : Fin n) := by
      have h' : adj3Pos2 n hn3 (⟨n - 5, by omega⟩ : Fin (n - 2)) = (⟨n - 3, by omega⟩ : Fin n) :=
        adj3Pos2_at_n5 n hn6 hn3
      simpa [hi1] using h'
  
    have hj0 : y ≠ adj3Pos0 n hn3 i1 := by
      intro h
      have h' : (y : Fin n) = (⟨n - 5, by omega⟩ : Fin n) := by
        simpa [hpos0_i1] using h
      have hv : n - 6 = n - 5 := congrArg Fin.val h'
      omega
  
    have hj1 : y ≠ adj3Pos1 n hn3 i1 := by
      intro h
      have h' : (y : Fin n) = (⟨n - 4, by omega⟩ : Fin n) := by
        simpa [hpos1_i1] using h
      have hv : n - 6 = n - 4 := congrArg Fin.val h'
      omega
  
    have hj2 : y ≠ adj3Pos2 n hn3 i1 := by
      intro h
      have h' : (y : Fin n) = (⟨n - 3, by omega⟩ : Fin n) := by
        simpa [hpos2_i1] using h
      have hv : n - 6 = n - 3 := congrArg Fin.val h'
      omega
  
    -- apply the fixed-point lemma
    have hyfix : adj3Perm n hn3 i1 y = y := by
      simpa using (adj3Perm_apply_of_ne n hn3 i1 y hj0 hj1 hj2)
  
    simpa [hyfix]
  
