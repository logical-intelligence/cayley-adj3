import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.lt_ne_adj3Pos012_of_lt_of_le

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

theorem Adj3Eval_last2_apply_of_lt_n5 (n : ℕ) (hn6 : 6 ≤ n) (hn3 : 3 ≤ n)
  (j : Fin n) (hj : j.1 < n - 5) :
  let i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
  let i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
  (Adj3Eval n hn3 [i1, i0]) j = j := by
    classical
    -- unfold the `let`-bindings in the statement
    simp (config := { zeta := true })
    -- name the two special indices
    set i0 : Fin (n - 2) := (⟨n - 5, by omega⟩ : Fin (n - 2))
    set i1 : Fin (n - 2) := (⟨n - 4, by omega⟩ : Fin (n - 2))
    -- evaluate the word
    have hEval : Adj3Eval n hn3 [i1, i0] = adj3Perm n hn3 i1 * adj3Perm n hn3 i0 := by
      rw [Adj3Eval_cons n hn3 i1 [i0]]
      rw [Adj3Eval_singleton n hn3 i0]
    -- show `j` is not one of the three moved positions for `i0`
    have ht0 : (n - 5) ≤ i0.1 := by
      simpa [i0]
    rcases lt_ne_adj3Pos012_of_lt_of_le n hn3 i0 (n - 5) j hj ht0 with ⟨hj00, hj01, hj02⟩
    have hfix0 : adj3Perm n hn3 i0 j = j :=
      adj3Perm_apply_of_ne n hn3 i0 j hj00 hj01 hj02
    -- and similarly for `i1`
    have ht1 : (n - 5) ≤ i1.1 := by
      -- `i1.1 = n - 4`
      simpa [i1] using (by omega : n - 5 ≤ n - 4)
    rcases lt_ne_adj3Pos012_of_lt_of_le n hn3 i1 (n - 5) j hj ht1 with ⟨hj10, hj11, hj12⟩
    have hfix1 : adj3Perm n hn3 i1 j = j :=
      adj3Perm_apply_of_ne n hn3 i1 j hj10 hj11 hj12
    -- conclude
    rw [hEval]
    -- multiplication of perms is composition
    simp [Equiv.Perm.mul_apply, hfix0, hfix1]
