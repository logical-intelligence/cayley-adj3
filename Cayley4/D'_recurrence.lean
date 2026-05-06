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

lemma _h52533_counterexample : D' 3 ≠ (3 - 1) + D' (3 - 2) := by
  native_decide

theorem D'_recurrence (n : ℕ) (hn : 5 ≤ n) : D' n = (n - 1) + D' (n - 2) := by
    unfold D'
    have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 5) hn
    have hrec : D n = (n - 1) + D (n - 2) := D_recurrence n hn3
    have hD : 1 ≤ D (n - 2) := by
      unfold D
      have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn
      have h2 : 2 ≤ n - 2 := by
        simpa using (Nat.sub_le_sub_right hn4 2)
      have h4sq : 4 ≤ (n - 2) ^ 2 := by
        have hmul : 2 * 2 ≤ (n - 2) * (n - 2) := Nat.mul_le_mul h2 h2
        simpa [pow_two] using hmul
      have hmul' : (1 : ℕ) * 4 ≤ (n - 2) ^ 2 := by
        simpa [one_mul] using h4sq
      -- try division lemma
      exact (Nat.le_div_iff_mul_le (by decide : 0 < (4 : ℕ))).2 hmul'
    calc
      D n - 1 = ((n - 1) + D (n - 2)) - 1 := by simpa [hrec]
      _ = (n - 1) + (D (n - 2) - 1) := by
        simpa [Nat.add_sub_assoc hD]
      _ = (n - 1) + D' (n - 2) := by rfl
