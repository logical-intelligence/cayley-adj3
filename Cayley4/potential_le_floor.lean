import Mathlib
import Cayley4.ceilHalf
import Cayley4.leftInvCount
import Cayley4.leftInvCount_le_val
import Cayley4.potential
import Cayley4.sum_range_ceilHalf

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

lemma _h7920_ceilHalf_mono : Monotone ceilHalf := by
  intro a b hab
  dsimp [ceilHalf]
  have hdiv : Monotone (fun t : ℕ => t / 2) :=
    (Nat.galoisConnection_mul_div (k := (2 : ℕ)) (by decide : 0 < (2 : ℕ))).monotone_u
  exact hdiv (Nat.add_le_add_right hab 1)

lemma _h7920_ceilHalf_two_mul (m : ℕ) : ceilHalf (2 * m) = m := by
  have h : Nat.div2 (2 * m + 1) = m := Nat.div2_bit1 m
  have h' := h
  rw [Nat.div2_val] at h'
  unfold ceilHalf
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'

lemma _h7920__h7920_ceilHalf_two_mul_add_one (m : ℕ) : ceilHalf (2 * m + 1) = m + 1 := by
  have h : Nat.div2 (2 * (m + 1)) = m + 1 := Nat.div2_bit0 (m + 1)
  have h' := h
  rw [Nat.div2_val] at h'
  unfold ceilHalf
  have hnum : 2 * m + 1 + 1 = 2 * (m + 1) := by
    ring
  rw [hnum]
  exact h'

lemma _h7920_sum_range__h7920_ceilHalf_two_mul (m : ℕ) : (Finset.range (2 * m)).sum (fun k => ceilHalf k) = m^2 := by
  classical
  induction m with
  | zero => simp [ceilHalf]
  | succ m ih =>
      have hA : (Finset.range (2 * m + 2)).sum (fun k => ceilHalf k)
          = (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) + ceilHalf (2 * m + 1) := by
        simpa [Nat.add_assoc] using
          (Finset.sum_range_succ (f := fun k : ℕ => ceilHalf k) (n := 2 * m + 1))
      have hB : (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k)
          = (Finset.range (2 * m)).sum (fun k => ceilHalf k) + ceilHalf (2 * m) := by
        simpa [Nat.add_assoc] using
          (Finset.sum_range_succ (f := fun k : ℕ => ceilHalf k) (n := 2 * m))
      calc
        (Finset.range (2 * Nat.succ m)).sum (fun k => ceilHalf k)
            = (Finset.range (2 * m + 2)).sum (fun k => ceilHalf k) := by
                simp [Nat.mul_succ, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = (Finset.range (2 * m)).sum (fun k => ceilHalf k) + ceilHalf (2 * m) + ceilHalf (2 * m + 1) := by
              rw [hA, hB]
        _ = m^2 + m + (m + 1) := by
              rw [ih, _h7920_ceilHalf_two_mul m, _h7920__h7920_ceilHalf_two_mul_add_one m]
        _ = (Nat.succ m)^2 := by
              simp [pow_two]
              ring

lemma _h7920__h7920_sum_range__h7920__h7920_ceilHalf_two_mul_add_one (m : ℕ) : (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) = m * (m + 1) := by
  classical
  have h : (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k)
      = (Finset.range (2 * m)).sum (fun k => ceilHalf k) + ceilHalf (2 * m) := by
    simpa [Nat.add_assoc] using
      (Finset.sum_range_succ (f := fun k : ℕ => ceilHalf k) (n := 2 * m))
  rw [h, _h7920_sum_range__h7920_ceilHalf_two_mul, _h7920_ceilHalf_two_mul]
  simp [pow_two]
  ring

lemma _h7920_sq_two_mul_div_four (m : ℕ) : (2 * m) ^ 2 / 4 = m^2 := by
  have h4 : (4 : ℕ) ≠ 0 := by decide
  have hmul : (2 * m) ^ 2 = (m * m) * 4 := by
    simp [pow_two]
    ring
  calc
    (2 * m) ^ 2 / 4 = ((m * m) * 4) / 4 := by simpa [hmul]
    _ = m * m := by
          simpa [Nat.mul_assoc] using (MulDivCancelClass.mul_div_cancel (a := m * m) (b := (4 : ℕ)) h4)
    _ = m^2 := by simp [pow_two]

lemma _h7920_sq_two_mul_add_one_div_four (m : ℕ) : (2 * m + 1) ^ 2 / 4 = m * (m + 1) := by
  have h4 : (4 : ℕ) ≠ 0 := by decide
  set q : ℕ := m * (m + 1)
  have hsq : (2 * m + 1) ^ 2 = 4 * q + 1 := by
    simp [pow_two, q]
    ring
  have hdvd : (4 : ℕ) ∣ 4 * q := dvd_mul_right 4 q
  calc
    (2 * m + 1) ^ 2 / 4 = (4 * q + 1) / 4 := by simpa [hsq]
    _ = (1 + 4 * q) / 4 := by
          simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    _ = 1 / 4 + (4 * q) / 4 := by
          simpa using (Nat.add_div_of_dvd_left (a := 1) (b := 4 * q) (c := 4) hdvd)
    _ = 0 + q := by
          have : (4 * q) / 4 = q := by
            simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
              (MulDivCancelClass.mul_div_cancel (a := q) (b := (4 : ℕ)) h4)
          simp [this]
    _ = q := by simp
    _ = m * (m + 1) := by simp [q]

lemma _h7920_sum_range_ceilHalf_calc (n : ℕ) : (Finset.range n).sum (fun k => ceilHalf k) = n^2 / 4 := by
  classical
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  ·
    calc
      (Finset.range (2 * m)).sum (fun k => ceilHalf k) = m^2 := _h7920_sum_range__h7920_ceilHalf_two_mul m
      _ = (2 * m) ^ 2 / 4 := by simpa using (_h7920_sq_two_mul_div_four m).symm
  ·
    calc
      (Finset.range (2 * m + 1)).sum (fun k => ceilHalf k) = m * (m + 1) := _h7920__h7920_sum_range__h7920__h7920_ceilHalf_two_mul_add_one m
      _ = (2 * m + 1) ^ 2 / 4 := by simpa using (_h7920_sq_two_mul_add_one_div_four m).symm

lemma _h7920_sum_univ_ceilHalf (n : ℕ) : (Finset.univ.sum (fun j : Fin n => ceilHalf j.1)) = n^2 / 4 := by
  classical
  have h := (Fin.sum_univ_eq_sum_range (f := ceilHalf) (n := n))
  have h' : (Finset.univ.sum (fun j : Fin n => ceilHalf j.1)) = (Finset.range n).sum (fun k => ceilHalf k) := by
    simpa using h
  simpa [h'] using (_h7920_sum_range_ceilHalf_calc n)

theorem potential_le_floor (n : ℕ) (π : Equiv.Perm (Fin n)) : potential n π ≤ n^2 / 4 := by
    classical
    unfold potential
    have hpot :
        (Finset.univ.sum fun j : Fin n => ceilHalf (leftInvCount n π j))
          ≤ (Finset.univ.sum fun j : Fin n => ceilHalf j.1) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact _h7920_ceilHalf_mono (leftInvCount_le_val n π j)
    have hsum : (Finset.univ.sum fun j : Fin n => ceilHalf j.1) = n^2 / 4 := by
      simpa using (_h7920_sum_univ_ceilHalf n)
    exact le_trans hpot (le_of_eq hsum)
  
