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
import Cayley4.adj3Pos0_at_n5
import Cayley4.adj3Pos0_swapStep
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_at_n5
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

theorem Adj3Eval_last2_apply_n2 (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n) :
  let i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 4, by omega⟩ : Fin n) := by
    classical
    have hn5 : 5 ≤ n := le_trans (by decide : 5 ≤ 6) hn6
    -- unfold the `let`-binders in the statement
    dsimp
    -- name the concrete indices
    set i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2)) with hi0
    set i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2)) with hi1
    set x : Fin n := (⟨n - 2, by omega⟩ : Fin n) with hx
    set y : Fin n := (⟨n - 4, by omega⟩ : Fin n) with hy
  
    -- expand the evaluation of `[i1, i0]`
    rw [Adj3Eval_cons (n := n) (hn := hn3) (i := i1) (w := [i0])]
    rw [Adj3Eval_cons (n := n) (hn := hn3) (i := i0) (w := [])]
    rw [Adj3Eval_nil (n := n) (hn3 := hn3)]
    -- reduce group operations and application
    simp [mul_assoc]
  
    -- compute that the last generator `i0` fixes `x`
    have hpos0_i0 : adj3Pos0 n hn3 i0 = (⟨n - 5, by omega⟩ : Fin n) := by
      simpa [hi0] using (adj3Pos0_at_n5 (n := n) (hn6 := hn6) (hn3 := hn3))
    have hpos1_i0 : adj3Pos1 n hn3 i0 = (⟨n - 4, by omega⟩ : Fin n) := by
      simpa [hi0] using (adj3Pos1_at_n5 (n := n) (hn6 := hn6) (hn3 := hn3))
    have hpos2_i0 : adj3Pos2 n hn3 i0 = (⟨n - 3, by omega⟩ : Fin n) := by
      simpa [hi0] using (adj3Pos2_at_n5 (n := n) (hn6 := hn6) (hn3 := hn3))
  
    have hx_ne_n5 : x ≠ (⟨n - 5, by omega⟩ : Fin n) := by
      intro h
      have hval : (x : ℕ) = n - 5 := by
        simpa using congrArg (fun z : Fin n => (z : ℕ)) h
      have hxval : (x : ℕ) = n - 2 := by
        simpa [hx]
      have hnat : n - 2 = n - 5 := by
        simpa [hxval] using hval
      have hlt : n - 5 < n - 2 := by omega
      exact (Nat.ne_of_lt hlt) hnat.symm
  
    have hx_ne_n4 : x ≠ (⟨n - 4, by omega⟩ : Fin n) := by
      intro h
      have hval : (x : ℕ) = n - 4 := by
        simpa using congrArg (fun z : Fin n => (z : ℕ)) h
      have hxval : (x : ℕ) = n - 2 := by
        simpa [hx]
      have hnat : n - 2 = n - 4 := by
        simpa [hxval] using hval
      have hlt : n - 4 < n - 2 := by omega
      exact (Nat.ne_of_lt hlt) hnat.symm
  
    have hx_ne_n3 : x ≠ (⟨n - 3, by omega⟩ : Fin n) := by
      intro h
      have hval : (x : ℕ) = n - 3 := by
        simpa using congrArg (fun z : Fin n => (z : ℕ)) h
      have hxval : (x : ℕ) = n - 2 := by
        simpa [hx]
      have hnat : n - 2 = n - 3 := by
        simpa [hxval] using hval
      have hlt : n - 3 < n - 2 := by omega
      exact (Nat.ne_of_lt hlt) hnat.symm
  
    have hx0 : x ≠ adj3Pos0 n hn3 i0 := by
      intro h
      apply hx_ne_n5
      simpa [hpos0_i0] using h
    have hx1 : x ≠ adj3Pos1 n hn3 i0 := by
      intro h
      apply hx_ne_n4
      simpa [hpos1_i0] using h
    have hx2 : x ≠ adj3Pos2 n hn3 i0 := by
      intro h
      apply hx_ne_n3
      simpa [hpos2_i0] using h
  
    have hfix0 : adj3Perm n hn3 i0 x = x :=
      adj3Perm_apply_of_ne (n := n) (hn := hn3) (i := i0) (j := x) hx0 hx1 hx2
  
    -- compute the action of `i1` on `x` (which is its `pos2`)
    have hpos2_i1 : adj3Pos2 n hn3 i1 = x := by
      simpa [hx, hi1] using (adj3Pos2_swapStep (n := n) (hn5 := hn5) (hn3 := hn3))
    have hpos0_i1 : adj3Pos0 n hn3 i1 = y := by
      simpa [hy, hi1] using (adj3Pos0_swapStep (n := n) (hn5 := hn5) (hn3 := hn3))
  
    have hstep : adj3Perm n hn3 i1 x = y := by
      rw [← hpos2_i1]
      simpa [hpos0_i1] using (adj3Perm_apply_pos2 (n := n) (hn := hn3) (i := i1))
  
    -- finish
    simpa [hfix0] using hstep
