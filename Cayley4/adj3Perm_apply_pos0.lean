import Mathlib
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

theorem adj3Perm_apply_pos0 (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) :
  adj3Perm n hn i (adj3Pos0 n hn i) = adj3Pos1 n hn i := by
    classical
    set a : Fin n := adj3Pos0 n hn i with ha
    set b : Fin n := adj3Pos1 n hn i with hb
    set c : Fin n := adj3Pos2 n hn i with hc
    have hab : a ≠ b := by
      intro h
      have hv : a.val = b.val := congrArg Fin.val h
      have hv' : i.1 = i.1 + 1 := by
        simpa [ha, hb, adj3Pos0, adj3Pos1] using hv
      exact (Nat.ne_of_lt (Nat.lt_succ_self i.1)) hv'
    have hac : a ≠ c := by
      intro h
      have hv : a.val = c.val := congrArg Fin.val h
      have hv' : i.1 = i.1 + 2 := by
        simpa [ha, hc, adj3Pos0, adj3Pos2] using hv
      have : i.1 ≠ i.1 + 2 := by
        exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      exact this hv'
    have hbc : b ≠ c := by
      intro h
      have hv : b.val = c.val := congrArg Fin.val h
      have hv' : i.1 + 1 = i.1 + 2 := by
        simpa [hb, hc, adj3Pos1, adj3Pos2] using hv
      have : i.1 + 1 ≠ i.1 + 2 := by
        exact Nat.ne_of_lt (Nat.lt_succ_self (i.1 + 1))
      exact this hv'
    have hab0 : adj3Pos0 n hn i ≠ adj3Pos1 n hn i := by
      simpa [ha, hb] using hab
    have hac0 : adj3Pos0 n hn i ≠ adj3Pos2 n hn i := by
      simpa [ha, hc] using hac
    have hbc0 : adj3Pos1 n hn i ≠ adj3Pos2 n hn i := by
      simpa [hb, hc] using hbc
    have hba0 : adj3Pos1 n hn i ≠ adj3Pos0 n hn i := by
      simpa using hab0.symm
    -- compute the permutation on position 0
    simp [adj3Perm, ha, hb, hc, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne,
      hab0, hac0, hbc0, hba0]
