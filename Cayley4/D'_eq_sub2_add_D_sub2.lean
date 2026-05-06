import Mathlib
import Cayley4.D
import Cayley4.D'
import Cayley4.D_recurrence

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

theorem D'_eq_sub2_add_D_sub2 (n : ℕ) (hn5 : 5 ≤ n) : D' n = (n - 2) + D (n - 2) := by
    have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 5) hn5
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 5) hn5
    unfold D'
    simp [D_recurrence n hn3]
    have h1lt : 1 < n := lt_of_lt_of_le (by decide : 1 < 2) hn2
    have hpos0 : 0 < n - 1 := Nat.sub_pos_of_lt h1lt
    have h1 : 1 ≤ n - 1 := Nat.succ_le_iff.2 hpos0
    calc
      ((n - 1) + D (n - 2)) - 1 = (D (n - 2) + (n - 1)) - 1 := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      _ = D (n - 2) + ((n - 1) - 1) := by
        simpa [Nat.add_assoc] using
          (Nat.add_sub_assoc (m := n - 1) (k := 1) h1 (n := D (n - 2)))
      _ = D (n - 2) + (n - 2) := by
        simp [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      _ = (n - 2) + D (n - 2) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
