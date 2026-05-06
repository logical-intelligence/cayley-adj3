import Mathlib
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

theorem lt_ne_adj3Pos012_of_lt_of_le (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) (t : ℕ) (j : Fin n)
  (hj : j.1 < t) (ht : t ≤ i.1) :
  j ≠ adj3Pos0 n hn3 i ∧ j ≠ adj3Pos1 n hn3 i ∧ j ≠ adj3Pos2 n hn3 i := by
    have hjlt : j.1 < i.1 := lt_of_lt_of_le hj ht
    constructor
    · intro h
      have hval : j.1 = i.1 := by
        simpa [adj3Pos0] using congrArg Fin.val h
      exact (Nat.ne_of_lt hjlt) hval
    · constructor
      · intro h
        have hval : j.1 = i.1 + 1 := by
          simpa [adj3Pos1] using congrArg Fin.val h
        have hjlt1 : j.1 < i.1 + 1 := by
          have hi : i.1 < i.1 + 1 := by
            simpa using Nat.lt_succ_self i.1
          exact lt_trans hjlt hi
        exact (Nat.ne_of_lt hjlt1) hval
      · intro h
        have hval : j.1 = i.1 + 2 := by
          simpa [adj3Pos2] using congrArg Fin.val h
        have hjlt2 : j.1 < i.1 + 2 := by
          have hi1 : i.1 < i.1 + 1 := by
            simpa using Nat.lt_succ_self i.1
          have hi2 : i.1 + 1 < i.1 + 2 := by
            simpa [Nat.add_assoc] using Nat.lt_succ_self (i.1 + 1)
          exact lt_trans (lt_trans hjlt hi1) hi2
        exact (Nat.ne_of_lt hjlt2) hval
