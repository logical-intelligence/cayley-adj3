import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Step
import Cayley4.Tail2Step_fst_val
import Cayley4.Tail2Step_snd_val
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2StepVal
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

theorem tail2_s_step_le_add_two_of_ne (n : ℕ) (hn3 : 3 ≤ n) (i : Fin (n - 2)) (a b : Fin n) (hab : a ≠ b) :
  tail2_s n a b ≤
    tail2_s n ((Tail2Step n hn3 i (a, b)).1) ((Tail2Step n hn3 i (a, b)).2) + 2 := by
    classical
    have habNat : a.1 ≠ b.1 := by
      intro h
      apply hab
      ext
      exact h
  
    by_cases hL : a.1 > b.1 <;>
    by_cases hR : ((Tail2Step n hn3 i (a, b)).1).1 > ((Tail2Step n hn3 i (a, b)).2).1
    all_goals
      -- remove the `if` in both occurrences of `tail2_s`
      simp [tail2_s, hL, hR]
      -- rewrite Tail2Step coordinate values using the axioms
      rw [Tail2Step_fst_val n hn3 i a b, Tail2Step_snd_val n hn3 i a b]
  
      -- now do the finite split needed to evaluate `tail2StepVal`
      by_cases ha0 : a.1 = i.1
      · -- a at i
        by_cases hb0 : b.1 = i.1
        · exfalso
          apply habNat
          simpa [ha0, hb0]
        · by_cases hb1 : b.1 = i.1 + 1
          · -- b at i+1
            first
            | (simp [tail2StepVal, ha0, hb0, hb1] ; omega)
            | simp [tail2StepVal, ha0, hb0, hb1]
          · by_cases hb2 : b.1 = i.1 + 2
            · -- b at i+2
              first
              | (simp [tail2StepVal, ha0, hb0, hb1, hb2] ; omega)
              | simp [tail2StepVal, ha0, hb0, hb1, hb2]
            · -- b other
              have hL' := hL
              have hR' := hR
              simp [ha0] at hL'
              simp [Tail2Step_fst_val n hn3 i a b, Tail2Step_snd_val n hn3 i a b, tail2StepVal,
                ha0, hb0, hb1, hb2] at hR'
              simp [tail2StepVal, ha0, hb0, hb1, hb2] at *
              omega
      · -- a not i
        by_cases ha1 : a.1 = i.1 + 1
        · -- a at i+1
          by_cases hb1 : b.1 = i.1 + 1
          · exfalso
            apply habNat
            simpa [ha1, hb1]
          · by_cases hb0 : b.1 = i.1
            ·
              first
              | (simp [tail2StepVal, ha0, ha1, hb0, hb1] ; omega)
              | simp [tail2StepVal, ha0, ha1, hb0, hb1]
            · by_cases hb2 : b.1 = i.1 + 2
              ·
                first
                | (simp [tail2StepVal, ha0, ha1, hb0, hb1, hb2] ; omega)
                | simp [tail2StepVal, ha0, ha1, hb0, hb1, hb2]
              ·
                first
                | (simp [tail2StepVal, ha0, ha1, hb0, hb1, hb2] ; omega)
                | simp [tail2StepVal, ha0, ha1, hb0, hb1, hb2]
        · -- a not i or i+1
          by_cases ha2 : a.1 = i.1 + 2
          · -- a at i+2
            by_cases hb2 : b.1 = i.1 + 2
            · exfalso
              apply habNat
              simpa [ha2, hb2]
            · by_cases hb0 : b.1 = i.1
              ·
                first
                | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hb2] ; omega)
                | simp [tail2StepVal, ha0, ha1, ha2, hb0, hb2]
              · by_cases hb1 : b.1 = i.1 + 1
                ·
                  first
                  | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2] ; omega)
                  | simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2]
                ·
                  first
                  | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2] ; omega)
                  | simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2]
          · -- a other
            by_cases hb0 : b.1 = i.1
            ·
              -- re-split comparisons to avoid the inconsistent `hL,hR` combination
              by_cases hLpos : a.1 > b.1
              ·
                first
                | contradiction
                | (
                  by_cases hRpos : ((Tail2Step n hn3 i (a, b)).1).1 > ((Tail2Step n hn3 i (a, b)).2).1
                  ·
                    first
                    | contradiction
                    | (first
                      | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hLpos, hRpos] ; omega)
                      | simp [tail2StepVal, ha0, ha1, ha2, hb0, hLpos, hRpos])
                  ·
                    first
                    | contradiction
                    | (
                      -- in this consistent subcase we can force a contradiction using the discrete interval {i+1,i+2}
                      have ha_gt_i : a.1 > i.1 := by simpa [hb0] using hLpos
                      have ha_ge_i1 : i.1 + 1 ≤ a.1 := Nat.succ_le_of_lt ha_gt_i
                      have ha1' : i.1 + 1 ≠ a.1 := by
                        intro h
                        exact ha1 h.symm
                      have hi1_lt_a : i.1 + 1 < a.1 := lt_of_le_of_ne ha_ge_i1 ha1'
                      have ha_ge_i2 : i.1 + 2 ≤ a.1 := Nat.succ_le_of_lt hi1_lt_a
                      have ha2' : i.1 + 2 ≠ a.1 := by
                        intro h
                        exact ha2 h.symm
                      have hi2_lt_a : i.1 + 2 < a.1 := lt_of_le_of_ne ha_ge_i2 ha2'
                      have ha_ge_i3 : i.1 + 3 ≤ a.1 := Nat.succ_le_of_lt hi2_lt_a
  
                      have hRnot' : ¬ tail2StepVal i.1 a.1 > tail2StepVal i.1 b.1 := by
                        have : ¬ ((Tail2Step n hn3 i (a, b)).1).1 > ((Tail2Step n hn3 i (a, b)).2).1 := hRpos
                        simpa [Tail2Step_fst_val n hn3 i a b, Tail2Step_snd_val n hn3 i a b] using this
                      have hRnot : ¬ (a.1 > i.1 + 2) := by
                        simpa [tail2StepVal, hb0, ha0, ha1, ha2] using hRnot'
                      have ha_le_i2 : a.1 ≤ i.1 + 2 := le_of_not_gt hRnot
  
                      have : i.1 + 3 ≤ i.1 + 2 := le_trans ha_ge_i3 ha_le_i2
                      have : False := by omega
                      exact False.elim this))
              ·
                first
                | contradiction
                | (first
                  | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hLpos] ; omega)
                  | simp [tail2StepVal, ha0, ha1, ha2, hb0, hLpos])
            · by_cases hb1 : b.1 = i.1 + 1
              ·
                first
                | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1] ; omega)
                | simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1]
              · by_cases hb2 : b.1 = i.1 + 2
                ·
                  first
                  | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2] ; omega)
                  | simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2]
                ·
                  first
                  | (simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2] ; omega)
                  | simp [tail2StepVal, ha0, ha1, ha2, hb0, hb1, hb2]
