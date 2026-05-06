import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Step
import Cayley4.Tail2Step_fst_val
import Cayley4.Tail2Step_snd_val
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.tail2StepVal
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

theorem tail2_dFormula_decrease_exists_of_b_le_n3 (n : ℕ) (hn4 : 4 ≤ n) (hn3 : 3 ≤ n) (a b : Fin n) (hab : a ≠ b)
  (hb : b.1 ≤ n - 3)
  (hne : (a, b) ≠ Tail2Target3 n hn3) :
  ∃ i : Fin (n - 2),
    tail2_dFormula n ((Tail2Step n hn3 i (a, b)).1) ((Tail2Step n hn3 i (a, b)).2) < tail2_dFormula n a b := by
    classical
    have hb_lt : b.1 < n - 2 := by
      omega
    refine ⟨⟨b.1, hb_lt⟩, ?_⟩
    let i : Fin (n - 2) := ⟨b.1, hb_lt⟩
    let a' : Fin n := (Tail2Step n hn3 i (a, b)).1
    let b' : Fin n := (Tail2Step n hn3 i (a, b)).2
    have ha' : a'.1 = tail2StepVal i.1 a.1 := by
      simpa [a'] using (Tail2Step_fst_val n hn3 i a b)
    have hb' : b'.1 = tail2StepVal i.1 b.1 := by
      simpa [b'] using (Tail2Step_snd_val n hn3 i a b)
    have hi : i.1 = b.1 := rfl
    have hab1 : a.1 ≠ b.1 := by
      intro h
      apply hab
      exact Fin.ext h
    have hb'val : b'.1 = b.1 + 2 := by
      simp [hb', hi, tail2StepVal]
  
    -- helper: move a subtraction by 2 out of a sum
    have sub_two_add (x y : ℕ) (hx : 2 ≤ x) : (x - 2) + y = (x + y) - 2 := by
      calc (x - 2) + y = y + (x - 2) := by ac_rfl
      _ = y + x - 2 := by
        simpa using (Eq.symm (Nat.add_sub_assoc (m := x) (k := 2) hx y))
      _ = x + y - 2 := by ac_rfl
  
    have hs0_ge2 : 2 ≤ tail2_s n a b := by
      by_cases hgt : a.1 > b.1
      · have : 2 ≤ (n - 1 - b.1) + (n - 1 - a.1) := by
          have hnb : 2 ≤ n - 1 - b.1 := by omega
          have hna : 0 ≤ n - 1 - a.1 := Nat.zero_le _
          omega
        simpa [tail2_s, hgt] using this
      · have hle : a.1 ≤ b.1 := Nat.le_of_not_gt hgt
        have : 2 ≤ (n - 1 - b.1) + (n - 1 - a.1) - 1 := by
          have hnb : 2 ≤ n - 1 - b.1 := by omega
          have hna : 2 ≤ n - 1 - a.1 := by
            have ha_le : a.1 ≤ n - 3 := le_trans hle hb
            omega
          omega
        simpa [tail2_s, hgt] using this
  
    have hs : tail2_s n a' b' = tail2_s n a b - 2 := by
      by_cases h1 : a.1 = b.1 + 1
      · have ha'val : a'.1 = b.1 := by
          have : tail2StepVal i.1 a.1 = b.1 := by
            simp [tail2StepVal, hi, h1, hab1]
          exact ha'.trans this
        have hgt0 : a.1 > b.1 := by omega
        have hgt1 : ¬(b.1 > b.1 + 2) := by omega
        simp [tail2_s, ha'val, hb'val, hgt0, hgt1, h1]
        omega
      · by_cases h2 : a.1 = b.1 + 2
        · have ha'val : a'.1 = b.1 + 1 := by
            have : tail2StepVal i.1 a.1 = b.1 + 1 := by
              simp [tail2StepVal, hi, h2, h1, hab1]
            exact ha'.trans this
          have hgt0 : a.1 > b.1 := by omega
          have hgt1 : ¬(b.1 + 1 > b.1 + 2) := by omega
          simp [tail2_s, ha'val, hb'val, hgt0, hgt1, h2]
          omega
        · have ha'val : a'.1 = a.1 := by
            have : tail2StepVal i.1 a.1 = a.1 := by
              simp [tail2StepVal, hi, hab1, h1, h2]
            exact ha'.trans this
          by_cases hgt : a.1 > b.1
          · have hgt2 : a.1 > b.1 + 2 := by omega
            have hgt' : a'.1 > b'.1 := by
              simpa [ha'val, hb'val] using hgt2
            have ht0 : tail2_s n a b = (n - 1 - b.1) + (n - 1 - a.1) := by
              simp [tail2_s, hgt]
            have ht1 : tail2_s n a' b' = (n - 1 - b'.1) + (n - 1 - a'.1) := by
              simp [tail2_s, hgt']
            have hnb2 : 2 ≤ n - 1 - b.1 := by omega
            have hbsub : n - 1 - b'.1 = (n - 1 - b.1) - 2 := by
              calc n - 1 - b'.1 = n - 1 - (b.1 + 2) := by simpa [hb'val]
              _ = n - 1 - b.1 - 2 := by
                simpa using (Eq.symm (Nat.sub_sub (n - 1) b.1 2))
              _ = (n - 1 - b.1) - 2 := by rfl
            have hsum : (n - 1 - b'.1) + (n - 1 - a'.1) = ((n - 1 - b.1) + (n - 1 - a.1)) - 2 := by
              calc (n - 1 - b'.1) + (n - 1 - a'.1)
                  = ((n - 1 - b.1) - 2) + (n - 1 - a.1) := by
                      simp [hbsub, ha'val]
              _ = ((n - 1 - b.1) + (n - 1 - a.1)) - 2 := by
                      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
                        (sub_two_add (n - 1 - b.1) (n - 1 - a.1) hnb2)
            calc tail2_s n a' b'
                = (n - 1 - b'.1) + (n - 1 - a'.1) := ht1
            _ = ((n - 1 - b.1) + (n - 1 - a.1)) - 2 := hsum
            _ = tail2_s n a b - 2 := by simpa [ht0]
          · have hgt2 : ¬(a.1 > b.1 + 2) := by
              have hle : a.1 ≤ b.1 := Nat.le_of_not_gt hgt
              omega
            have hgt' : ¬(a'.1 > b'.1) := by
              simpa [ha'val, hb'val] using hgt2
            have ht0 : tail2_s n a b = (n - 1 - b.1) + (n - 1 - a.1) - 1 := by
              simp [tail2_s, hgt]
            have ht1 : tail2_s n a' b' = (n - 1 - b'.1) + (n - 1 - a'.1) - 1 := by
              simp [tail2_s, hgt']
            have hnb2 : 2 ≤ n - 1 - b.1 := by omega
            have hbsub : n - 1 - b'.1 = (n - 1 - b.1) - 2 := by
              calc n - 1 - b'.1 = n - 1 - (b.1 + 2) := by simpa [hb'val]
              _ = n - 1 - b.1 - 2 := by
                simpa using (Eq.symm (Nat.sub_sub (n - 1) b.1 2))
              _ = (n - 1 - b.1) - 2 := by rfl
            have hsum : (n - 1 - b'.1) + (n - 1 - a'.1) = ((n - 1 - b.1) + (n - 1 - a.1)) - 2 := by
              calc (n - 1 - b'.1) + (n - 1 - a'.1)
                  = ((n - 1 - b.1) - 2) + (n - 1 - a.1) := by
                      simp [hbsub, ha'val]
              _ = ((n - 1 - b.1) + (n - 1 - a.1)) - 2 := by
                      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
                        (sub_two_add (n - 1 - b.1) (n - 1 - a.1) hnb2)
            calc tail2_s n a' b'
                = (n - 1 - b'.1) + (n - 1 - a'.1) - 1 := ht1
            _ = (((n - 1 - b.1) + (n - 1 - a.1)) - 2) - 1 := by
                  simpa using congrArg (fun z => z - 1) hsum
            _ = ((n - 1 - b.1) + (n - 1 - a.1)) - 3 := by
                  simp [Nat.sub_sub, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = (((n - 1 - b.1) + (n - 1 - a.1)) - 1) - 2 := by
                  simp [Nat.sub_sub, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = tail2_s n a b - 2 := by simpa [ht0]
  
    have hbmod : b'.1 % 2 = b.1 % 2 := by
      simpa [hb'val] using (Nat.add_modEq_right b.1 2)
    have hodd0 : Odd (tail2_s n a b - 2) ↔ Odd (tail2_s n a b) := by
      simpa using (Nat.odd_sub hs0_ge2)
    have hodd : Odd (tail2_s n a' b') ↔ Odd (tail2_s n a b) := by
      simpa [hs] using hodd0
  
    have hcond : (Odd (tail2_s n a' b') ∨ b'.1 % 2 ≠ (n - 1) % 2) ↔
        (Odd (tail2_s n a b) ∨ b.1 % 2 ≠ (n - 1) % 2) := by
      constructor
      · intro h
        rcases h with hO | hP
        · left
          exact (hodd.mp hO)
        · right
          simpa [hbmod] using hP
      · intro h
        rcases h with hO | hP
        · left
          exact (hodd.mpr hO)
        · right
          simpa [hbmod] using hP
  
    have hs_add : tail2_s n a' b' + 2 = tail2_s n a b := by
      calc tail2_s n a' b' + 2 = (tail2_s n a b - 2) + 2 := by simpa [hs]
      _ = tail2_s n a b := Nat.sub_add_cancel hs0_ge2
  
    have hrewrite : tail2_s n a b + 1 = (tail2_s n a' b' + 1) + 2 := by
      calc tail2_s n a b + 1 = (tail2_s n a' b' + 2) + 1 := by
            simpa [hs_add]
      _ = tail2_s n a' b' + (2 + 1) := by
            simp [Nat.add_assoc]
      _ = tail2_s n a' b' + (1 + 2) := by
            simp [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]
      _ = (tail2_s n a' b' + 1) + 2 := by
            simp [Nat.add_assoc]
  
    have hdiv : (tail2_s n a b + 1) / 2 = (tail2_s n a' b' + 1) / 2 + 1 := by
      calc (tail2_s n a b + 1) / 2 = ((tail2_s n a' b' + 1) + 2) / 2 := by
            simpa [hrewrite]
      _ = (tail2_s n a' b' + 1) / 2 + 2 / 2 := by
            simpa using
              (Nat.add_div_of_dvd_left (a := tail2_s n a' b' + 1) (b := 2) (c := 2) (by decide : 2 ∣ 2))
      _ = (tail2_s n a' b' + 1) / 2 + 1 := by simp
  
    by_cases hc0 : (Odd (tail2_s n a b) ∨ b.1 % 2 ≠ (n - 1) % 2)
    · have hc1 : (Odd (tail2_s n a' b') ∨ b'.1 % 2 ≠ (n - 1) % 2) := (hcond).2 hc0
      have hleft : tail2_dFormula n a' b' = (tail2_s n a' b' + 1) / 2 + 1 := by
        simp [tail2_dFormula, hc1]
      have hright : tail2_dFormula n a b = (tail2_s n a b + 1) / 2 + 1 := by
        simp [tail2_dFormula, hc0]
      have hright' : tail2_dFormula n a b = (tail2_s n a' b' + 1) / 2 + 2 := by
        calc tail2_dFormula n a b = (tail2_s n a b + 1) / 2 + 1 := hright
        _ = ((tail2_s n a' b' + 1) / 2 + 1) + 1 := by
              simp [hdiv, Nat.add_assoc]
        _ = (tail2_s n a' b' + 1) / 2 + 2 := by
              -- (x+1)+1 = x+2
              simpa using (Nat.add_assoc ((tail2_s n a' b' + 1) / 2) 1 1)
      have hx : (tail2_s n a' b' + 1) / 2 + 1 < (tail2_s n a' b' + 1) / 2 + 2 := by
        exact Nat.lt_succ_self ((tail2_s n a' b' + 1) / 2 + 1)
      have : tail2_dFormula n a' b' < tail2_dFormula n a b := by
        simpa [hleft, hright'] using hx
      simpa [a', b'] using this
    · have hc1 : ¬(Odd (tail2_s n a' b') ∨ b'.1 % 2 ≠ (n - 1) % 2) := by
        intro h
        apply hc0
        exact (hcond).1 h
      have hleft : tail2_dFormula n a' b' = (tail2_s n a' b' + 1) / 2 := by
        simp [tail2_dFormula, hc1]
      have hright : tail2_dFormula n a b = (tail2_s n a b + 1) / 2 := by
        simp [tail2_dFormula, hc0]
      have hright' : tail2_dFormula n a b = (tail2_s n a' b' + 1) / 2 + 1 := by
        calc tail2_dFormula n a b = (tail2_s n a b + 1) / 2 := hright
        _ = (tail2_s n a' b' + 1) / 2 + 1 := by simpa [hdiv]
      have hx : (tail2_s n a' b' + 1) / 2 < (tail2_s n a' b' + 1) / 2 + 1 := by
        exact Nat.lt_succ_self ((tail2_s n a' b' + 1) / 2)
      have : tail2_dFormula n a' b' < tail2_dFormula n a b := by
        simpa [hleft, hright'] using hx
      simpa [a', b'] using this
