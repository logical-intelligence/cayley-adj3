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

theorem adj3Perm_mem_alternating (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 2)) : adj3Perm n hn i ∈ alternatingGroup (Fin n) := by
    classical
    -- Reduce membership in the alternating group to a sign computation.
    rw [Equiv.Perm.mem_alternatingGroup]
    -- Show our permutation is a three-cycle, hence has sign 1.
    have h01 : adj3Pos0 n hn i ≠ adj3Pos1 n hn i := by
      intro h
      have hv : (i.1 : ℕ) = i.1 + 1 := by
        simpa [adj3Pos0, adj3Pos1] using congrArg Fin.val h
      exact (ne_of_lt (Nat.lt_succ_self i.1)) hv
    have h02 : adj3Pos0 n hn i ≠ adj3Pos2 n hn i := by
      intro h
      have hv : (i.1 : ℕ) = i.1 + 2 := by
        simpa [adj3Pos0, adj3Pos2] using congrArg Fin.val h
      have hlt : i.1 < i.1 + 2 := by
        exact lt_trans (Nat.lt_succ_self i.1) (by simpa [Nat.add_assoc] using Nat.lt_succ_self (i.1 + 1))
      exact (ne_of_lt hlt) hv
    have h21 : adj3Pos2 n hn i ≠ adj3Pos1 n hn i := by
      intro h
      have hv : (i.1 + 2 : ℕ) = i.1 + 1 := by
        simpa [adj3Pos2, adj3Pos1] using congrArg Fin.val h
      have hne : (i.1 + 1 : ℕ) ≠ i.1 + 2 := ne_of_lt (by simpa [Nat.add_assoc] using Nat.lt_succ_self (i.1 + 1))
      exact hne hv.symm
    have h3 : Equiv.Perm.IsThreeCycle (adj3Perm n hn i) := by
      -- unfold `adj3Perm` to a product of two swaps and use the standard lemma.
      simpa [adj3Perm] using
        (Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := adj3Pos0 n hn i)
          (b := adj3Pos2 n hn i) (c := adj3Pos1 n hn i) h02 h01 h21)
    -- A three-cycle is even.
    simpa using h3.sign
