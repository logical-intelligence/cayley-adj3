import Mathlib
import Cayley4.ceilHalf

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

theorem ceilHalf_add_two_le (t : ℕ) : ceilHalf (t + 2) ≤ ceilHalf t + 1 := by
    unfold ceilHalf
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · have ht : (2 * k + 1) / 2 = k := by
        have h := Nat.div2_bit1 k
        rw [Nat.div2_val] at h
        exact h
      have hl : (2 * k + 2 + 1) / 2 = k + 1 := by
        have h := Nat.div2_bit1 (k + 1)
        rw [Nat.div2_val] at h
        have hn : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by
          ring
        simpa [hn] using h
      rw [hl, ht]
    · have hr : (2 * k + 1 + 1) / 2 = k + 1 := by
        have h := Nat.div2_bit0 (k + 1)
        rw [Nat.div2_val] at h
        have hn : 2 * k + 1 + 1 = 2 * (k + 1) := by
          ring
        simpa [hn] using h
      have hl : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by
        have h := Nat.div2_bit0 (k + 2)
        rw [Nat.div2_val] at h
        have hn : 2 * k + 1 + 2 + 1 = 2 * (k + 2) := by
          ring
        simpa [hn] using h
      rw [hl, hr]
  
