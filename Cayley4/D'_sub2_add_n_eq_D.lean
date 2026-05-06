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

theorem D'_sub2_add_n_eq_D (n : ℕ) (hn5 : 5 ≤ n) : n + D' (n - 2) = D n := by
    have hn3 : 3 ≤ n := by
      omega
    have hn1 : 1 ≤ n := by
      omega
    have hrec : D n = (n - 1) + D (n - 2) := D_recurrence n hn3
    dsimp [D']
    rw [hrec]
    have hDpos : 1 ≤ D (n - 2) := by
      -- it suffices to show `0 < D (n - 2)`
      apply (Nat.succ_le_iff).2
      dsimp [D]
      have hm2 : 2 ≤ n - 2 := by
        omega
      have hsq : 4 ≤ (n - 2) ^ 2 := by
        have hmul : 2 * 2 ≤ (n - 2) * (n - 2) := by
          exact Nat.mul_le_mul hm2 hm2
        simpa [pow_two] using hmul
      exact Nat.div_pos hsq (by decide)
    calc
      n + (D (n - 2) - 1) = n + D (n - 2) - 1 := by
        simpa using (Nat.add_sub_assoc (m := D (n - 2)) (k := 1) hDpos n).symm
      _ = D (n - 2) + n - 1 := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      _ = D (n - 2) + (n - 1) := by
        simpa using (Nat.add_sub_assoc (m := n) (k := 1) hn1 (D (n - 2)))
      _ = (n - 1) + D (n - 2) := by
        ac_rfl
  
