import Mathlib
import Cayley4.range2ActionVal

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

theorem range2ActionVal_eq_self_of_lt_or_gt (start len t : ℕ) (h : t < start ∨ start + 2 * len < t) :
  range2ActionVal start len t = t := by
    rcases h with hlt | hgt
    · have hne : t ≠ start + 2 * len := by
        intro heq
        have hge : start ≤ t := by
          simpa [heq] using (Nat.le_add_right start (2 * len))
        exact (Nat.not_lt_of_ge hge) hlt
      have hnot : ¬(start ≤ t ∧ t < start + 2 * len) := by
        intro ht
        exact (Nat.not_le_of_gt hlt) ht.1
      simp [range2ActionVal, hne, hnot]
    · have hne : t ≠ start + 2 * len := by
        exact ne_of_gt hgt
      have hnot : ¬(start ≤ t ∧ t < start + 2 * len) := by
        intro ht
        exact (Nat.not_lt_of_ge (Nat.le_of_lt hgt)) ht.2
      simp [range2ActionVal, hne, hnot]
