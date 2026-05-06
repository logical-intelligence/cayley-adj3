import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.GadgetGWord
import Cayley4.GadgetGWordNat
import Cayley4.GadgetGWord_action_lt_even
import Cayley4.GadgetGWord_action_lt_odd
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.gadgetIdx
import Cayley4.gadgetIdxVal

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

theorem GadgetGWord_action_lt (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3))
  (j : Fin n) (hj : j.1 < n - 2) :
  (Adj3Eval n (by omega) (GadgetGWord n hn5 s)) j = gadgetIdx n hn5 s j hj := by
    classical
    apply Fin.ext
    simp [gadgetIdx]
    by_cases hnEven : n % 2 = 0
    · simpa using
        (GadgetGWord_action_lt_even n hn5 s hnEven (by omega) j hj)
    · have hnOdd : n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · exfalso
          exact hnEven h0
        · exact h1
      simpa using
        (GadgetGWord_action_lt_odd n hn5 s hnOdd (by omega) j hj)
