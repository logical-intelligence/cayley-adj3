import Mathlib
import Cayley4.Tail2Target3
import Cayley4.tail2_dFormula
import Cayley4.tail2_dFormula_target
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

theorem tail2_dFormula_eq_zero_iff_eq_target (n : ℕ) (hn4 : 4 ≤ n) (hn3 : 3 ≤ n) (a b : Fin n) (hab : a ≠ b) :
  tail2_dFormula n a b = 0 ↔ (a, b) = Tail2Target3 n hn3 := by
    classical
    constructor
    · intro h
      set s : ℕ := tail2_s n a b with hs
      have h0 : (s + 1) / 2 + (if decide (Odd s ∨ b.1 % 2 ≠ (n - 1) % 2) then 1 else 0) = 0 := by
        simpa [tail2_dFormula, hs] using h
      have hparts : (s + 1) / 2 = 0 ∧ (if decide (Odd s ∨ b.1 % 2 ≠ (n - 1) % 2) then 1 else 0) = 0 := by
        exact (add_eq_zero).1 h0
      have hslt : s + 1 < 2 := by
        have := (Nat.div_eq_zero_iff_lt (k := 2) (x := s + 1) (by decide)).1 hparts.1
        simpa using this
      have hs0 : s = 0 := by
        omega
      have hsTail : tail2_s n a b = 0 := by
        simpa [hs] using hs0
  
      set t : ℕ := (n - 1 - b.1) + (n - 1 - a.1) with ht
      have hst : (if a.1 > b.1 then t else t - 1) = 0 := by
        simpa [tail2_s, ht] using hsTail
  
      by_cases hgt : a.1 > b.1
      · have ht0 : t = 0 := by
          simpa [hgt] using hst
        have hsum0' : (n - 1 - b.1) + (n - 1 - a.1) = 0 := by
          simpa [t, ht] using ht0
        have hsum0 : (n - 1 - b.1) = 0 ∧ (n - 1 - a.1) = 0 := by
          exact (add_eq_zero).1 hsum0'
        have hbge : n - 1 ≤ b.1 := (tsub_eq_zero_iff_le).1 (by simpa using hsum0.1)
        have hage : n - 1 ≤ a.1 := (tsub_eq_zero_iff_le).1 (by simpa using hsum0.2)
        have hbval : b.1 = n - 1 := by omega
        have haval : a.1 = n - 1 := by omega
        have hab' : a = b := by
          apply Fin.ext
          simpa [haval, hbval]
        exact (hab hab').elim
      · have hle : a.1 ≤ b.1 := le_of_not_gt hgt
        have htSub : t - 1 = 0 := by
          simpa [hgt] using hst
        have htle1 : t ≤ 1 := (tsub_eq_zero_iff_le).1 (by simpa using htSub)
        have htne0 : t ≠ 0 := by
          intro ht0
          have hsum0' : (n - 1 - b.1) + (n - 1 - a.1) = 0 := by
            simpa [t, ht] using ht0
          have hsum0 : (n - 1 - b.1) = 0 ∧ (n - 1 - a.1) = 0 := (add_eq_zero).1 hsum0'
          have hbge : n - 1 ≤ b.1 := (tsub_eq_zero_iff_le).1 (by simpa using hsum0.1)
          have hage : n - 1 ≤ a.1 := (tsub_eq_zero_iff_le).1 (by simpa using hsum0.2)
          have hbval : b.1 = n - 1 := by omega
          have haval : a.1 = n - 1 := by omega
          have hab' : a = b := by
            apply Fin.ext
            simpa [haval, hbval]
          exact hab hab'
        have ht1 : t = 1 := by
          have htpos : 0 < t := Nat.pos_of_ne_zero htne0
          omega
  
        set x : ℕ := n - 1 - b.1 with hx
        set y : ℕ := n - 1 - a.1 with hy
        have hxy1 : x + y = 1 := by
          have : (n - 1 - b.1) + (n - 1 - a.1) = 1 := by
            simpa [t, ht] using ht1
          simpa [hx, hy] using this
        have hxle : x ≤ y := by
          have : n - 1 - b.1 ≤ n - 1 - a.1 := tsub_le_tsub_left hle (n - 1)
          simpa [hx.symm, hy.symm] using this
        have hx0 : x = 0 := by
          omega
        have hy1 : y = 1 := by
          omega
        have hx0' : n - 1 - b.1 = 0 := by simpa [hx] using hx0
        have hy1' : n - 1 - a.1 = 1 := by simpa [hy] using hy1
  
        have hbge : n - 1 ≤ b.1 := (tsub_eq_zero_iff_le).1 hx0'
        have hbval : b.1 = n - 1 := by
          omega
  
        have ha_le : a.1 ≤ n - 1 := by
          omega
        have hEq : n - 1 = 1 + a.1 := by
          have := (tsub_eq_iff_eq_add_of_le ha_le).1 hy1'
          simpa [add_assoc, add_comm, add_left_comm] using this
        have haval : a.1 = n - 2 := by
          omega
  
        have ha : a = (⟨n - 2, by omega⟩ : Fin n) := by
          apply Fin.ext
          simpa [haval]
        have hb : b = (⟨n - 1, by omega⟩ : Fin n) := by
          apply Fin.ext
          simpa [hbval]
  
        ext <;> simp [Tail2Target3, ha, hb]
  
    · intro hpair
      cases hpair
      simpa [Tail2Target3] using tail2_dFormula_target n hn3
