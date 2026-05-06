import Mathlib
import Cayley4.add_two_mul_succ
import Cayley4.add_two_mul_succ_sub_one
import Cayley4.flatMapPairsActionVal
import Cayley4.flatMapPairsActionVal_shift_start2
import Cayley4.pairActionVal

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

theorem flatMapPairsActionVal_succ (start len t : ℕ) (hstart : 1 ≤ start) :
  flatMapPairsActionVal start (Nat.succ len) t = pairActionVal start (flatMapPairsActionVal (start + 2) len t) := by
    classical
    have hE : start + 2 * Nat.succ len = start + 2 + 2 * len := add_two_mul_succ start len
    have hEm1 : start + 2 * Nat.succ len - 1 = start + 1 + 2 * len := add_two_mul_succ_sub_one start len
  
    by_cases htE : t = start + 2 + 2 * len
    · subst htE
      have hin : flatMapPairsActionVal (start + 2) len (start + 2 + 2 * len) = start + 2 := by
        have := flatMapPairsActionVal_shift_start2 (start := start) (len := len)
          (t := start + 2 + 2 * len) hstart
        simpa [hE, hEm1]
      simp [flatMapPairsActionVal, pairActionVal, hE, hEm1, hin]
  
    · by_cases htEm1 : t = start + 1 + 2 * len
      · subst htEm1
        have hne : start + 1 + 2 * len ≠ start + 2 + 2 * len := by omega
        have hin : flatMapPairsActionVal (start + 2) len (start + 1 + 2 * len) = start + 1 := by
          have := flatMapPairsActionVal_shift_start2 (start := start) (len := len)
            (t := start + 1 + 2 * len) hstart
          simpa [hE, hEm1, hne]
        simp [flatMapPairsActionVal, pairActionVal, hE, hEm1, htE, hin]
  
      · by_cases htInt : start - 1 ≤ t ∧ t < start + 1 + 2 * len
        · have hL : flatMapPairsActionVal start (Nat.succ len) t = t + 2 := by
            simp [flatMapPairsActionVal, hE, hEm1, htE, htEm1, htInt]
  
          by_cases htInner : start + 1 ≤ t
          · have hin : flatMapPairsActionVal (start + 2) len t = t + 2 := by
              have := flatMapPairsActionVal_shift_start2 (start := start) (len := len) (t := t) hstart
              have htInner' : start + 1 ≤ t ∧ t < start + 1 + 2 * len := ⟨htInner, htInt.2⟩
              simpa [hE, hEm1, htE, htEm1, htInner'] using this
  
            have hne0 : t ≠ start := by omega
            have hne1 : t + 1 ≠ start := by omega
            have hne2 : t + 2 ≠ start := by omega
            have hne_m1 : t + 2 ≠ start - 1 := by omega
            rw [hL]
            rw [hin]
            simp [pairActionVal, hne0, hne1, hne2, hne_m1]
  
          · have ht_lt : t < start + 1 := lt_of_not_ge htInner
            have ht_cases : t = start - 1 ∨ t = start := by
              have : start - 1 ≤ t ∧ t < start + 1 := ⟨htInt.1, ht_lt⟩
              omega
            have hin : flatMapPairsActionVal (start + 2) len t = t := by
              have := flatMapPairsActionVal_shift_start2 (start := start) (len := len) (t := t) hstart
              have htInnerF : ¬(start + 1 ≤ t ∧ t < start + 1 + 2 * len) := by
                intro h
                exact htInner h.1
              simpa [hE, hEm1, htE, htEm1, htInnerF] using this
  
            rw [hL]
            rw [hin]
            cases ht_cases with
            | inl htm1 =>
                subst htm1
                have hcalc : start - 1 + 2 = start + 1 := by
                  have hsub : start - 1 + 1 = start := Nat.sub_add_cancel hstart
                  have := congrArg (fun x => x + 1) hsub
                  simpa [Nat.add_assoc] using this
                have hneA : ¬start = start + 1 + 2 := by omega
                have hneB : (start - 1 : ℕ) ≠ start := by omega
                simpa [hcalc] using (by simp [pairActionVal, hneA, hneB])
            | inr ht0 =>
                subst ht0
                simp [pairActionVal]
  
        · -- outside of the big interval
          have htE' : t ≠ start + 2 * Nat.succ len := by
            simpa [hE] using htE
          have htEm1' : t ≠ start + 2 * Nat.succ len - 1 := by
            simpa [hEm1] using htEm1
          have htInt' : ¬(start - 1 ≤ t ∧ t < start + 2 * Nat.succ len - 1) := by
            simpa [hEm1] using htInt
  
          have hL : flatMapPairsActionVal start (Nat.succ len) t = t := by
            unfold flatMapPairsActionVal
            rw [if_neg htE']
            rw [if_neg htEm1']
            rw [if_neg htInt']
  
          have htInnerF : ¬ (start + 1 ≤ t ∧ t < start + 1 + 2 * len) := by
            intro h
            apply htInt
            refine ⟨?_, h.2⟩
            have : start - 1 ≤ start + 1 := by omega
            exact le_trans this h.1
  
          have hin : flatMapPairsActionVal (start + 2) len t = t := by
            have := flatMapPairsActionVal_shift_start2 (start := start) (len := len) (t := t) hstart
            simpa [hE, hEm1, htE, htEm1, htInnerF] using this
  
          cases len with
          | zero =>
              have hts2 : t ≠ start + 2 := by simpa using htE
              have hts1 : t ≠ start + 1 := by simpa using htEm1
              have hts0 : t ≠ start := by
                intro h
                subst h
                apply htInt
                omega
              have htsm1 : t ≠ start - 1 := by
                intro h
                subst h
                apply htInt
                omega
              rw [hL]
              rw [hin]
              simp [pairActionVal, hts2, hts1, hts0, htsm1]
  
          | succ len' =>
              have hts2 : t ≠ start + 2 := by
                intro h
                subst h
                apply htInt
                omega
              have hts1 : t ≠ start + 1 := by
                intro h
                subst h
                apply htInt
                omega
              have hts0 : t ≠ start := by
                intro h
                subst h
                apply htInt
                omega
              have htsm1 : t ≠ start - 1 := by
                intro h
                subst h
                apply htInt
                omega
              rw [hL]
              rw [hin]
              simp [pairActionVal, hts2, hts1, hts0, htsm1]
