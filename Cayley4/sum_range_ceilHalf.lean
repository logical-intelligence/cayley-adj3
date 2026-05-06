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

open scoped BigOperators

theorem sum_range_ceilHalf (n : ℕ) : (Finset.range n).sum (fun k => ceilHalf k) = n^2 / 4 := by
    classical
  
    -- values of `ceilHalf` on even / odd arguments
    have ceilHalf_two_mul (m : ℕ) : ceilHalf (2 * m) = m := by
      unfold ceilHalf
      calc
        (2 * m + 1) / 2 = Nat.div2 (2 * m + 1) := by
          simpa [Nat.div2_val] using (Nat.div2_val (2 * m + 1)).symm
        _ = m := by
          simpa using Nat.div2_bit1 m
  
    have ceilHalf_two_mul_add_one (m : ℕ) : ceilHalf (2 * m + 1) = m + 1 := by
      unfold ceilHalf
      have h : 2 * m + 1 + 1 = 2 * (m + 1) := by
        ring
      rw [h]
      calc
        (2 * (m + 1)) / 2 = Nat.div2 (2 * (m + 1)) := by
          simpa [Nat.div2_val] using (Nat.div2_val (2 * (m + 1))).symm
        _ = m + 1 := by
          simpa using Nat.div2_bit0 (m + 1)
  
    -- compute the sum over an even range
    have sum_even : ∀ m : ℕ, (Finset.range (2 * m)).sum (fun k => ceilHalf k) = m ^ 2 := by
      intro m
      induction m with
      | zero =>
          simp [ceilHalf]
      | succ m ih =>
          have hsucc1 :
              (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) =
                (Finset.range (2 * m)).sum (fun k => ceilHalf k) + ceilHalf (2 * m) := by
            simpa using
              (Finset.sum_range_succ (f := fun k : ℕ => ceilHalf k) (n := 2 * m))
  
          have hsucc2 :
              (Finset.range (2 * m + 2)).sum (fun k => ceilHalf k) =
                (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) + ceilHalf (2 * m + 1) := by
            simpa [Nat.add_assoc] using
              (Finset.sum_range_succ (f := fun k : ℕ => ceilHalf k) (n := 2 * m + 1))
  
          calc
            (Finset.range (2 * (m + 1))).sum (fun k => ceilHalf k)
                = (Finset.range (2 * m + 2)).sum (fun k => ceilHalf k) := by
                    simp [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
            _ = (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) + ceilHalf (2 * m + 1) := hsucc2
            _ = ((Finset.range (2 * m)).sum (fun k => ceilHalf k) + ceilHalf (2 * m)) +
                  ceilHalf (2 * m + 1) := by
                    simpa [hsucc1, Nat.add_assoc]
            _ = (m ^ 2 + m) + (m + 1) := by
                    simp [ih, ceilHalf_two_mul, ceilHalf_two_mul_add_one, Nat.add_assoc]
            _ = (m + 1) ^ 2 := by
                    simp [pow_two]
                    ring
  
    -- split on parity of `n`
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- even case: n = 2*m
      rw [sum_even m]
      have hsq : (2 * m) ^ 2 = m ^ 2 * 4 := by
        simp [pow_two]
        ring
      rw [hsq]
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using (Nat.mul_div_right (m ^ 2) 4).symm
    · -- odd case: n = 2*m+1
      have hsucc :
          (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) =
            (Finset.range (2 * m)).sum (fun k => ceilHalf k) + ceilHalf (2 * m) := by
        simpa using
          (Finset.sum_range_succ (f := fun k : ℕ => ceilHalf k) (n := 2 * m))
  
      rw [hsucc, sum_even m, ceilHalf_two_mul m]
  
      have hsq : (2 * m + 1) ^ 2 = (m ^ 2 + m) * 4 + 1 := by
        simp [pow_two]
        ring
  
      rw [hsq]
  
      have hdiv : ((m ^ 2 + m) * 4 + 1) / 4 = ((m ^ 2 + m) * 4) / 4 + 1 / 4 := by
        have hdvd : 4 ∣ (m ^ 2 + m) * 4 := by
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            (dvd_mul_right 4 (m ^ 2 + m))
        simpa using
          (Nat.add_div_of_dvd_right (a := (m ^ 2 + m) * 4) (b := 1) (c := 4) hdvd)
  
      rw [hdiv]
      simp [Nat.mul_div_right, Nat.add_assoc]
