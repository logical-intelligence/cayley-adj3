import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.Tail2Eval
import Cayley4.Tail2Length
import Cayley4.Tail2Length_le_dFormula
import Cayley4.Tail2Target3
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.div2_le_of_le_two_mul_add_one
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

theorem Tail2Length_le_pred_of_ne_bad (n : ℕ) (hn4 : 4 ≤ n) (a b : Fin n) (hab : a ≠ b)
  (hne : (a, b) ≠ ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) :
  Tail2Length n (by omega) a b ≤ n - 1 := by
    classical
    have hTL : Tail2Length n (by omega) a b ≤ tail2_dFormula n a b :=
      Tail2Length_le_dFormula n hn4 a b hab
  
    have hd : tail2_dFormula n a b ≤ n - 1 := by
      set s : ℕ := tail2_s n a b with hs
  
      have hsle : s ≤ 2 * n - 4 := by
        have htail : tail2_s n a b ≤ 2 * n - 4 := by
          by_cases hb0 : b.1 = 0
          · have ha_ne0 : a.1 ≠ 0 := by
              intro ha0
              apply hab
              apply Fin.ext
              simpa [hb0, ha0]
            have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha_ne0
            have ha_ne1 : a.1 ≠ 1 := by
              intro ha1
              apply hne
              ext <;> simp [hb0, ha1]
            have ha1le : 1 ≤ a.1 := Nat.succ_le_of_lt ha_pos
            have ha_gt1 : 1 < a.1 :=
              lt_of_le_of_ne ha1le (by simpa using ha_ne1.symm)
            have ha2 : 2 ≤ a.1 := Nat.succ_le_iff.2 ha_gt1
  
            have hterm2 : n - 1 - a.1 ≤ n - 3 := by
              have h' : n - 1 - a.1 ≤ n - 1 - 2 :=
                Nat.sub_le_sub_left ha2 (n - 1)
              simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
  
            have hsum : (n - 1) + (n - 1 - a.1) ≤ 2 * n - 4 := by
              have h1 : (n - 1) + (n - 1 - a.1) ≤ (n - 1) + (n - 3) :=
                Nat.add_le_add_left hterm2 (n - 1)
              have h2 : (n - 1) + (n - 3) ≤ 2 * n - 4 := by
                omega
              exact le_trans h1 h2
  
            simpa [tail2_s, hb0, ha_pos, Nat.sub_zero, Nat.add_assoc, Nat.add_left_comm,
              Nat.add_comm] using hsum
  
          · have hbpos : 1 ≤ b.1 := Nat.succ_le_iff.2 (Nat.pos_of_ne_zero hb0)
            by_cases hgt : a.1 > b.1
            · have ha1 : 1 ≤ a.1 := le_trans hbpos (Nat.le_of_lt hgt)
  
              have hterm1 : n - 1 - b.1 ≤ n - 2 := by
                have h' : n - 1 - b.1 ≤ n - 1 - 1 :=
                  Nat.sub_le_sub_left hbpos (n - 1)
                simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
  
              have hterm2 : n - 1 - a.1 ≤ n - 2 := by
                have h' : n - 1 - a.1 ≤ n - 1 - 1 :=
                  Nat.sub_le_sub_left ha1 (n - 1)
                simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
  
              have hsum : (n - 1 - b.1) + (n - 1 - a.1) ≤ 2 * n - 4 := by
                have h1 :
                    (n - 1 - b.1) + (n - 1 - a.1) ≤ (n - 2) + (n - 2) :=
                  Nat.add_le_add hterm1 hterm2
                have h2 : (n - 2) + (n - 2) ≤ 2 * n - 4 := by
                  omega
                exact le_trans h1 h2
  
              simpa [tail2_s, hgt, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsum
  
            · have hterm1 : n - 1 - b.1 ≤ n - 2 := by
                have h' : n - 1 - b.1 ≤ n - 1 - 1 :=
                  Nat.sub_le_sub_left hbpos (n - 1)
                simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'
  
              have hterm2 : n - 1 - a.1 ≤ n - 1 := Nat.sub_le _ _
  
              have ht : (n - 1 - b.1) + (n - 1 - a.1) ≤ 2 * n - 3 := by
                have h1 :
                    (n - 1 - b.1) + (n - 1 - a.1) ≤ (n - 2) + (n - 1) :=
                  Nat.add_le_add hterm1 hterm2
                have h2 : (n - 2) + (n - 1) ≤ 2 * n - 3 := by
                  omega
                exact le_trans h1 h2
  
              have hs' :
                  ((n - 1 - b.1) + (n - 1 - a.1)) - 1 ≤ 2 * n - 4 := by
                have hsub := Nat.sub_le_sub_right ht 1
                have htmp : 2 * n - 3 - 1 = 2 * n - 4 := by
                  omega
                simpa [htmp] using hsub
  
              simpa [tail2_s, hgt, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs'
  
        simpa [hs] using htail
  
      have hs1 : s + 1 ≤ 2 * (n - 2) + 1 := by
        omega
  
      have hdiv : (s + 1) / 2 ≤ n - 2 :=
        div2_le_of_le_two_mul_add_one (m := s + 1) (k := n - 2) hs1
  
      have hextra :
          (if decide (Odd s ∨ b.1 % 2 ≠ (n - 1) % 2) then 1 else 0) ≤ 1 := by
        by_cases h : decide (Odd s ∨ b.1 % 2 ≠ (n - 1) % 2) <;> simp [h]
  
      have hsum :
          (s + 1) / 2 +
              (if decide (Odd s ∨ b.1 % 2 ≠ (n - 1) % 2) then 1 else 0) ≤
            (n - 2) + 1 :=
        Nat.add_le_add hdiv hextra
  
      have hnm1 : (n - 2) + 1 = n - 1 := by
        omega
  
      simpa [tail2_dFormula, hs, hnm1] using hsum
  
    exact le_trans hTL hd
  
