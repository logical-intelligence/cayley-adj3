import Mathlib
import Cayley4.D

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

lemma _h44788_D_even (k : ℕ) : D (2 * k) = k ^ 2 := by
  unfold D
  have h : (2 * k) ^ 2 = 4 * (k ^ 2) := by
    simp [pow_two]
    ring
  rw [h]
  simpa [Nat.mul_div_right, show 0 < (4 : ℕ) by decide]


lemma _h44788_D_odd (k : ℕ) : D (2 * k + 1) = k * (k + 1) := by
  unfold D
  have h : (2 * k + 1) ^ 2 = 1 + (k * (k + 1)) * 4 := by
    simp [pow_two]
    ring
  rw [h]
  have hdiv := Nat.add_mul_div_right 1 (k * (k + 1)) (z := 4) (by decide : 0 < (4 : ℕ))
  simpa using hdiv


theorem D_recurrence (n : ℕ) (hn : 3 ≤ n) : D n = (n - 1) + D (n - 2) := by
    classical
    rcases Nat.even_or_odd n with hnEven | hnOdd
    · rcases (even_iff_exists_two_mul.mp hnEven) with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by
        intro hk0
        subst hk0
        simp at hn
      cases k with
      | zero => cases hk0 rfl
      | succ k =>
          have hsub2 : 2 * Nat.succ k - 2 = 2 * k := by
            simp [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          have hsub1 : 2 * Nat.succ k - 1 = 2 * k + 1 := by
            omega
          -- rewrite the subtractions, then use the explicit formula for D on even numbers
          rw [hsub1, hsub2]
          rw [_h44788_D_even (Nat.succ k), _h44788_D_even k]
          -- now a pure polynomial identity
          simp [Nat.succ_eq_add_one, pow_two]
          ring
    · rcases (odd_iff_exists_bit1.mp hnOdd) with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by
        intro hk0
        subst hk0
        simp at hn
      cases k with
      | zero => cases hk0 rfl
      | succ k =>
          have hsub1 : (2 * Nat.succ k + 1) - 1 = 2 * Nat.succ k := by
            simp
          have hsub2 : (2 * Nat.succ k + 1) - 2 = 2 * k + 1 := by
            omega
          rw [hsub1, hsub2]
          rw [_h44788_D_odd (Nat.succ k), _h44788_D_odd k]
          simp [Nat.succ_eq_add_one, pow_two]
          ring
