import Mathlib
import Cayley4.tail2_dFormula
import Cayley4.tail2_s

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

theorem tail2_dFormula_pair01_eq (n : ℕ) (hn5 : 5 ≤ n) (hEven : n % 2 = 0) :
  tail2_dFormula n (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) = n - 2 := by
    classical
    -- unfold and simplify at the specific pair (0,1)
    simp [tail2_dFormula, tail2_s]
    -- abbreviate the intermediate value s
    set s : ℕ := n - 1 - 1 + (n - 1) - 1 with hs_def
  
    -- compute (n - 1) % 2 = 1 from n % 2 = 0
    have h1le : 1 ≤ n := le_trans (by decide : (1 : ℕ) ≤ 5) hn5
    have hn2 : 2 ≤ n := le_trans (by decide : (2 : ℕ) ≤ 5) hn5
    have h1le' : 1 ≤ n - 1 := by
      have h := Nat.sub_le_sub_right hn2 1
      simpa using h
    have hnm1 : n - 1 = n - 2 + 1 := by
      have h := Nat.sub_add_cancel h1le'
      have h' : n - 2 + 1 = n - 1 := by
        simpa [Nat.sub_sub, Nat.add_assoc] using h
      exact h'.symm
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel h1le
    have hmod : (n - 1) % 2 = 1 := by
      have hmod' : (n - 1 + 1) % 2 = 0 := by
        simpa [hn_eq] using hEven
      exact (Nat.succ_mod_two_eq_zero_iff (m := n - 1)).1 hmod'
  
    -- compute s = 2 * (n - 2)
    have hs : s = 2 * (n - 2) := by
      -- unfold s
      rw [hs_def]
      calc
        n - 1 - 1 + (n - 1) - 1
            = (n - 2 + (n - 1)) - 1 := by
                simp [Nat.sub_sub, Nat.add_assoc]
        _ = (n - 2 + (n - 2 + 1)) - 1 := by
                simp [hnm1, Nat.add_assoc]
        _ = ((n - 2) + (n - 2) + 1) - 1 := by
                simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        _ = (n - 2) + (n - 2) := by
                simpa [Nat.add_assoc] using
                  (Nat.add_sub_cancel_right ((n - 2) + (n - 2)) 1)
        _ = 2 * (n - 2) := by
                simp [two_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  
    have hOdd : ¬ Odd s := by
      have : s % 2 = 0 := by
        simp [hs]
      exact (Nat.not_odd_iff).2 this
  
    have hcond : ¬(Odd s ∨ ¬1 = (n - 1) % 2) := by
      intro h
      rcases h with h' | h'
      · exact hOdd h'
      · exact h' (by simpa [hmod])
  
    -- kill the indicator term
    simp [hcond]
  
    -- the remaining goal is `(s + 1) / 2 = n - 2`.
    -- compute the division term using the `div2` computation lemma
    have hdiv : (2 * (n - 2) + 1) / 2 = n - 2 := by
      have h := Nat.div2_bit1 (n - 2)
      -- rewrite `div2` as `/ 2` without allowing simp to close the goal
      -- (simp would rewrite `div2 (2 * k + 1)` directly).
      rw [Nat.div2_val] at h
      exact h
  
    -- finish by rewriting `s`.
    -- After rewriting, the goal becomes exactly `hdiv`.
    simpa [hs, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hdiv
