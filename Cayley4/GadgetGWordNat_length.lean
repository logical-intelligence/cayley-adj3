import Mathlib
import Cayley4.GadgetGWordNat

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

lemma _h84680_length_flatMap_pair (l : List ℕ) :
    (l.flatMap (fun j => [j, j - 1])).length = 2 * l.length := by
    induction l with
    | nil => simp [List.length_flatMap]
    | cons a l ih =>
        simp [List.length_flatMap, Function.comp, ih]
        ring

theorem GadgetGWordNat_length (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) :
  (GadgetGWordNat n hn5 s).length = n := by
    classical
    by_cases hnEven : n % 2 = 0
    ·
      have hslt : (s.1 : ℕ) < n - 3 := s.2
      by_cases hsEven : s.1 % 2 = 0
      ·
        have hs1_le : s.1 + 1 ≤ n - 3 := Nat.succ_le_of_lt hslt
        have hn3 : 3 ≤ n := le_trans (by decide : (3 : ℕ) ≤ 5) hn5
        have ha_dvd : 2 ∣ (s.1 : ℕ) := Nat.dvd_of_mod_eq_zero hsEven
        have hnEvenE : Even n := (Nat.even_iff).2 hnEven
        have haEvenE : Even (s.1 : ℕ) := (Nat.even_iff).2 hsEven
        have hn3Odd : Odd (n - 3) := Nat.Even.sub_odd hn3 hnEvenE (by decide : Odd 3)
        have ha1Odd : Odd (s.1 + 1) := haEvenE.add_one
        have hmEven : Even (n - 3 - (s.1 + 1)) := Nat.Odd.sub_odd hn3Odd ha1Odd
        have hm_dvd : 2 ∣ (n - 3 - (s.1 + 1)) := (even_iff_two_dvd).1 hmEven
        have ha_div : (s.1 : ℕ) / 2 + (s.1 : ℕ) / 2 = s.1 := by
          calc
            (s.1 : ℕ) / 2 + (s.1 : ℕ) / 2 = ((s.1 : ℕ) / 2) * 2 := by ring
            _ = s.1 := by simpa using (Nat.div_mul_cancel ha_dvd)
        have hm_div : (n - 3 - (s.1 + 1)) / 2 * 2 = (n - 3 - (s.1 + 1)) := Nat.div_mul_cancel hm_dvd
        have hm_term : ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 = (n - 3 - (s.1 + 1)) + 2 := by
          calc
            ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 = ((n - 3 - (s.1 + 1)) / 2) * 2 + 1 * 2 := by ring
            _ = (n - 3 - (s.1 + 1)) + 2 := by simp [hm_div]
        have hdecomp : (n - 3 - (s.1 + 1)) + (s.1 + 1) = n - 3 := tsub_add_cancel_of_le hs1_le
        simp [GadgetGWordNat, hnEven, hsEven, hs1_le, List.length_append, List.length_range',
          _h84680_length_flatMap_pair]
        have : (s.1 : ℕ) / 2 + 1 + (s.1 / 2 + ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 + 1)
              = (s.1 / 2 + s.1 / 2) + ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 + 2 := by ring
        calc
          (s.1 : ℕ) / 2 + 1 + (s.1 / 2 + ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 + 1)
              = (s.1 / 2 + s.1 / 2) + ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 + 2 := this
          _ = s.1 + ((n - 3 - (s.1 + 1)) + 2) + 2 := by simp [ha_div, hm_term]
          _ = s.1 + (n - 3 - (s.1 + 1)) + 4 := by ring
          _ = (n - 3 - (s.1 + 1)) + (s.1 + 1) + 3 := by ring
          _ = (n - 3) + 3 := by simp [hdecomp]
          _ = n := by simpa [Nat.sub_add_cancel hn3]
      ·
        have hsOdd : Odd (s.1 : ℕ) := by
          have hne : ¬Even (s.1 : ℕ) := by
            intro hE
            exact hsEven ((Nat.even_iff).1 hE)
          exact (Nat.not_even_iff_odd).1 hne
        have hs1_mod1 : s.1 % 2 = 1 := (Nat.odd_iff).1 hsOdd
        have hs_le : s.1 ≤ n - 4 := by
          have := Nat.le_pred_of_lt hslt
          simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        have hn4 : 4 ≤ n := le_trans (by decide : (4 : ℕ) ≤ 5) hn5
        have hnEvenE : Even n := (Nat.even_iff).2 hnEven
        have hn4Even : Even (n - 4) := Even.tsub hnEvenE (by decide : Even 4)
        have hn4mod : (n - 4) % 2 = 0 := (Nat.even_iff).1 hn4Even
        have hs_ne : (s.1 : ℕ) ≠ n - 4 := by
          intro h
          apply hsEven
          simpa [h] using hn4mod
        have hs_lt4 : (s.1 : ℕ) < n - 4 := lt_of_le_of_ne hs_le hs_ne
        have hs1_le' : s.1 + 1 ≤ n - 4 := Nat.succ_le_of_lt hs_lt4
        have hsucc : (n - 4) + 1 = n - 3 := by omega
        have hs2_le : s.1 + 2 ≤ n - 3 := by
          have hs2_le' : s.1 + 2 ≤ (n - 4) + 1 := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.add_le_add_right hs1_le' 1
          simpa [hsucc, Nat.add_assoc] using hs2_le'
        have hn3 : 3 ≤ n := le_trans (by decide : (3 : ℕ) ≤ 5) hn5
        have hn3Odd : Odd (n - 3) := Nat.Even.sub_odd hn3 hnEvenE (by decide : Odd 3)
        have haEvenE : Even (s.1 + 1) := hsOdd.add_one
        have ha_dvd : 2 ∣ (s.1 + 1) := (even_iff_two_dvd).1 haEvenE
        have ha1Odd : Odd (s.1 + 1 + 1) := haEvenE.add_one
        have hmEven : Even (n - 3 - (s.1 + 1 + 1)) := Nat.Odd.sub_odd hn3Odd ha1Odd
        have hm_dvd : 2 ∣ (n - 3 - (s.1 + 1 + 1)) := (even_iff_two_dvd).1 hmEven
        have ha_div : (s.1 + 1) / 2 + (s.1 + 1) / 2 = s.1 + 1 := by
          calc
            (s.1 + 1) / 2 + (s.1 + 1) / 2 = ((s.1 + 1) / 2) * 2 := by ring
            _ = s.1 + 1 := by simpa using (Nat.div_mul_cancel ha_dvd)
        have hm_div : (n - 3 - (s.1 + 1 + 1)) / 2 * 2 = (n - 3 - (s.1 + 1 + 1)) :=
          Nat.div_mul_cancel hm_dvd
        have hm_term : ((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 = (n - 3 - (s.1 + 1 + 1)) + 2 := by
          calc
            ((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 = ((n - 3 - (s.1 + 1 + 1)) / 2) * 2 + 1 * 2 := by ring
            _ = (n - 3 - (s.1 + 1 + 1)) + 2 := by simp [hm_div]
        have hdecomp : (n - 3 - (s.1 + 2)) + (s.1 + 2) = n - 3 := tsub_add_cancel_of_le hs2_le
        simp [GadgetGWordNat, hnEven, hsEven, hs1_mod1, hs2_le, List.length_append,
          List.length_range', _h84680_length_flatMap_pair]
        have : (s.1 + 1) / 2 + 1 + ((s.1 + 1) / 2 + ((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 + 1)
              = ((s.1 + 1) / 2 + (s.1 + 1) / 2) + ((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 + 2 := by
          ring
        calc
          (s.1 + 1) / 2 + 1 + ((s.1 + 1) / 2 + ((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 + 1)
              = ((s.1 + 1) / 2 + (s.1 + 1) / 2) + ((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 + 2 := this
          _ = (s.1 + 1) + ((n - 3 - (s.1 + 1 + 1)) + 2) + 2 := by simp [ha_div, hm_term]
          _ = (s.1 + 1) + (n - 3 - (s.1 + 1 + 1)) + 4 := by ring
          _ = (n - 3 - (s.1 + 2)) + (s.1 + 2) + 3 := by ring
          _ = (n - 3) + 3 := by simp [hdecomp]
          _ = n := by simpa [Nat.sub_add_cancel hn3]
    ·
      have hnOdd : Odd n := by
        have hne : ¬Even n := by
          intro hE
          exact hnEven ((Nat.even_iff).1 hE)
        exact (Nat.not_even_iff_odd).1 hne
      have hn3 : 3 ≤ n := le_trans (by decide : (3 : ℕ) ≤ 5) hn5
      have hn3Even : Even (n - 3) := Nat.Odd.sub_odd hnOdd (by decide : Odd 3)
      have hslt : (s.1 : ℕ) < n - 3 := s.2
      by_cases hsEven : s.1 % 2 = 0
      ·
        have hn4 : 4 ≤ n := le_trans (by decide : (4 : ℕ) ≤ 5) hn5
        have hs_le : s.1 ≤ n - 4 := by
          have := Nat.le_pred_of_lt hslt
          simpa [Nat.sub_sub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        have hn4Odd : Odd (n - 4) := Nat.Odd.sub_even hn4 hnOdd (by decide : Even 4)
        have hn4mod1 : (n - 4) % 2 = 1 := (Nat.odd_iff).1 hn4Odd
        have hs_ne : (s.1 : ℕ) ≠ n - 4 := by
          intro h
          have hsmod1 : s.1 % 2 = 1 := by simpa [h] using hn4mod1
          have : (0 : ℕ) = 1 := by simpa [hsEven] using hsmod1
          exact Nat.zero_ne_one this
        have hs_lt4 : (s.1 : ℕ) < n - 4 := lt_of_le_of_ne hs_le hs_ne
        have hs2_le : s.1 + 2 ≤ n - 3 := by omega
  
        have ha_dvd : 2 ∣ (s.1 : ℕ) := Nat.dvd_of_mod_eq_zero hsEven
        have hsEvenE : Even (s.1 : ℕ) := (Nat.even_iff).2 hsEven
        have hs2Even : Even (s.1 + 2) := hsEvenE.add (by decide : Even 2)
        have hmEven : Even (n - 3 - (s.1 + 2)) := Even.tsub hn3Even hs2Even
        have hm_dvd : 2 ∣ (n - 3 - (s.1 + 2)) := (even_iff_two_dvd).1 hmEven
        have ha_div : (s.1 : ℕ) / 2 * 2 = s.1 := Nat.div_mul_cancel ha_dvd
        have hm_div : (n - 3 - (s.1 + 2)) / 2 * 2 = (n - 3 - (s.1 + 2)) := Nat.div_mul_cancel hm_dvd
        have hm_term : ((n - 3 - (s.1 + 2)) / 2 + 1) * 2 = (n - 3 - (s.1 + 2)) + 2 := by
          calc
            ((n - 3 - (s.1 + 2)) / 2 + 1) * 2 = ((n - 3 - (s.1 + 2)) / 2) * 2 + 1 * 2 := by ring
            _ = (n - 3 - (s.1 + 2)) + 2 := by simp [hm_div]
        have hdecomp : (n - 3 - (s.1 + 2)) + (s.1 + 2) = n - 3 := tsub_add_cancel_of_le hs2_le
  
        simp [GadgetGWordNat, hnEven, hsEven, hs2_le, List.length_append, List.length_range',
          _h84680_length_flatMap_pair]
        -- finish with arithmetic
        calc
          (s.1 : ℕ) / 2 * 2 + (((n - 3 - (s.1 + 1 + 1)) / 2 + 1) * 2 + 1 + 1 + 1)
              = s.1 + (((n - 3 - (s.1 + 2)) / 2 + 1) * 2 + 3) := by
                  simp [ha_div, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  ring
          _ = s.1 + ((n - 3 - (s.1 + 2)) + 2 + 3) := by simp [hm_term]
          _ = (n - 3 - (s.1 + 2)) + (s.1 + 2) + 3 := by ring
          _ = (n - 3) + 3 := by simp [hdecomp]
          _ = n := by simpa [Nat.sub_add_cancel hn3]
      ·
        have hsOdd : Odd (s.1 : ℕ) := by
          have hne : ¬Even (s.1 : ℕ) := by
            intro hE
            exact hsEven ((Nat.even_iff).1 hE)
          exact (Nat.not_even_iff_odd).1 hne
        have hs1_mod1 : s.1 % 2 = 1 := (Nat.odd_iff).1 hsOdd
        have hs1_le : s.1 + 1 ≤ n - 3 := Nat.succ_le_of_lt hslt
  
        have hs1Even : Even (s.1 + 1) := hsOdd.add_one
        have hmEven : Even (n - 3 - (s.1 + 1)) := Even.tsub hn3Even hs1Even
        have hm_dvd : 2 ∣ (n - 3 - (s.1 + 1)) := (even_iff_two_dvd).1 hmEven
  
        have hs_sub_dvd : 2 ∣ (s.1 - 1) := by
          refine ⟨s.1 / 2, ?_⟩
          simpa [Nat.mul_comm] using (Nat.two_mul_odd_div_two hs1_mod1).symm
        have hs_div : (s.1 - 1) / 2 * 2 = (s.1 - 1) := Nat.div_mul_cancel hs_sub_dvd
  
        have hm_div : (n - 3 - (s.1 + 1)) / 2 * 2 = (n - 3 - (s.1 + 1)) := Nat.div_mul_cancel hm_dvd
        have hm_term : ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 = (n - 3 - (s.1 + 1)) + 2 := by
          calc
            ((n - 3 - (s.1 + 1)) / 2 + 1) * 2 = ((n - 3 - (s.1 + 1)) / 2) * 2 + 1 * 2 := by ring
            _ = (n - 3 - (s.1 + 1)) + 2 := by simp [hm_div]
        have hdecomp : (n - 3 - (s.1 + 1)) + (s.1 + 1) = n - 3 := tsub_add_cancel_of_le hs1_le
        have hs_pos : 0 < (s.1 : ℕ) := Odd.pos hsOdd
        have hs_one_le : 1 ≤ (s.1 : ℕ) := Nat.succ_le_of_lt hs_pos
        have hsub : s.1 - 1 + 2 = s.1 + 1 := by omega
  
        simp [GadgetGWordNat, hnEven, hsEven, hs1_mod1, hs1_le, List.length_append,
          List.length_range', _h84680_length_flatMap_pair]
        calc
          (s.1 - 1) / 2 * 2 + (((n - 3 - (s.1 + 1)) / 2 + 1) * 2 + 1 + 1 + 1)
              = (s.1 - 1) + (((n - 3 - (s.1 + 1)) / 2 + 1) * 2 + 3) := by
                  simp [hs_div, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  ring
          _ = (s.1 - 1) + ((n - 3 - (s.1 + 1)) + 2 + 3) := by simp [hm_term]
          _ = (s.1 - 1 + 2) + (n - 3 - (s.1 + 1)) + 3 := by ring
          _ = (s.1 + 1) + (n - 3 - (s.1 + 1)) + 3 := by simp [hsub]
          _ = (n - 3 - (s.1 + 1)) + (s.1 + 1) + 3 := by ring
          _ = (n - 3) + 3 := by simp [hdecomp]
          _ = n := by simpa [Nat.sub_add_cancel hn3]
  
