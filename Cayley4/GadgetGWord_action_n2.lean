import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_append_apply
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_flatMap_pairs_actionVal
import Cayley4.Adj3Eval_flatMap_pairs_transport
import Cayley4.Adj3Eval_flatMap_pairs_transport_pred
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Eval_pair
import Cayley4.Adj3Eval_range2_actionVal
import Cayley4.Adj3Eval_range2_transport
import Cayley4.Adj3Eval_singleton
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.GadgetGWord
import Cayley4.GadgetGWordNat
import Cayley4.GadgetGWordNat_mem_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Perm_gadget4
import Cayley4.adj3Perm_gadget4_rev
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.flatMapPairsActionVal
import Cayley4.range2ActionVal
import Cayley4.seg1_len_bound_lt
import Cayley4.seg4_len_bound_lt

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

theorem GadgetGWord_action_n2 (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) :
  (Adj3Eval n (by omega) (GadgetGWord n hn5 s)) (⟨n - 2, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := by
    classical
    have hn3 : 3 ≤ n := by omega
    haveI : NeZero (n - 2) := ⟨by omega⟩
    by_cases hnEven : n % 2 = 0
    · -- even n
      have hnEven' : Even n := (Nat.even_iff.2 hnEven)
      let c : ℕ := if s.1 % 2 = 0 then s.1 else s.1 + 1
      let x : ℕ := if s.1 % 2 = 1 then c else c + 1
      have hx : x = s.1 + 1 := by
        by_cases hs : s.1 % 2 = 0
        · simp [x, c, hs]
        · have hs1 : s.1 % 2 = 1 := by
            have h01 := Nat.mod_two_eq_zero_or_one s.1
            cases h01 with
            | inl h0 => cases hs h0
            | inr h1 => exact h1
          simp [x, c, hs, hs1]
      have hcEven : Even c := by
        by_cases hs : s.1 % 2 = 0
        · have : Even s.1 := (Nat.even_iff.2 hs)
          simpa [c, hs] using this
        · have hs1 : s.1 % 2 = 1 := by
            have h01 := Nat.mod_two_eq_zero_or_one s.1
            cases h01 with
            | inl h0 => cases hs h0
            | inr h1 => exact h1
          have hsOdd : Odd s.1 := (Nat.odd_iff.2 hs1)
          have : Even (s.1 + 1) := hsOdd.add_one
          simpa [c, hs] using this
      have hOdd_n3 : Odd (n - 3) := by
        exact Nat.Even.sub_odd (h := hn3) hnEven' (by decide : Odd 3)
      have hcLe : c ≤ n - 3 := by
        by_cases hs : s.1 % 2 = 0
        · simpa [c, hs] using (Nat.le_of_lt s.isLt)
        · have : s.1 + 1 ≤ n - 3 := Nat.succ_le_of_lt s.isLt
          simpa [c, hs] using this
      have hcNe : c ≠ n - 3 := by
        intro h
        have : Even (n - 3) := by simpa [h] using hcEven
        have hn3notEven : ¬Even (n - 3) := (Nat.not_even_iff_odd).2 hOdd_n3
        exact hn3notEven this
      have hcLt : c < n - 3 := lt_of_le_of_ne hcLe hcNe
      have hc1 : c + 1 ≤ n - 3 := Nat.succ_le_of_lt hcLt
      let len4 : ℕ := (n - 3 - (c + 1)) / 2 + 1
      let seg1Nat : List ℕ := List.range' 0 (c / 2 + 1) 2
      let seg3Nat : List ℕ := List.range' 0 (c / 2) 2
      let seg4Nat : List ℕ := (List.range' (c + 1) len4 2).flatMap (fun j => [j, j - 1])
      have hNat : GadgetGWordNat n hn5 s = seg1Nat ++ (x :: seg3Nat) ++ seg4Nat := by
        simp [GadgetGWordNat, hnEven, c, x, seg1Nat, seg3Nat, seg4Nat, len4, hc1]
      have hG : GadgetGWord n hn5 s = (seg1Nat ++ (x :: seg3Nat) ++ seg4Nat).map (fun j => Fin.ofNat' (n - 2) j) := by
        simp [GadgetGWord, hNat]
      let w1 : Adj3Word n := seg1Nat.map (fun j => Fin.ofNat' (n - 2) j)
      let w3 : Adj3Word n := seg3Nat.map (fun j => Fin.ofNat' (n - 2) j)
      let w4 : Adj3Word n := seg4Nat.map (fun j => Fin.ofNat' (n - 2) j)
      have hmap : (seg1Nat ++ (x :: seg3Nat) ++ seg4Nat).map (fun j => Fin.ofNat' (n - 2) j)
          = w1 ++ (Fin.ofNat' (n - 2) x :: w3) ++ w4 := by
        simp [w1, w3, w4, List.map_append]
      rw [hG, hmap]
      have ht0 : n - 2 < n := by omega
      have hdEven : Even (n - 3 - (c + 1)) := by
        have hcOdd1 : Odd (c + 1) := hcEven.add_one
        exact Nat.Odd.sub_odd hOdd_n3 hcOdd1
      have h2d : 2 * ((n - 3 - (c + 1)) / 2) = (n - 3 - (c + 1)) :=
        Nat.two_mul_div_two_of_even hdEven
      have h2d' : (n - 3 - (c + 1)) = 2 * ((n - 3 - (c + 1)) / 2) := by
        simpa using h2d.symm
      have htw4eq : n - 2 = (c + 1) + 2 * len4 - 1 := by
        have hadd : (c + 1) + (n - 3 - (c + 1)) = n - 3 := by
          simpa using (add_tsub_cancel_of_le hc1)
        dsimp [len4]
        calc
          n - 2 = (n - 3) + 1 := by omega
          _ = ((c + 1) + (n - 3 - (c + 1))) + 1 := by simpa [hadd]
          _ = (c + 1) + (n - 3 - (c + 1)) + 1 := by omega
          _ = (c + 1) + (2 * ((n - 3 - (c + 1)) / 2)) + 1 := by
                simpa using (congrArg (fun t => (c + 1) + t + 1) h2d')
          _ = (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1) - 1 := by omega
      have hw4 : (Adj3Eval n hn3 w4) (⟨n - 2, ht0⟩ : Fin n) = (⟨c, by omega⟩ : Fin n) := by
        have hstart : 1 ≤ c + 1 := by omega
        have hx' : (c + 1) + 2 * len4 < n := by
          simpa [len4] using (seg4_len_bound_lt n c hc1)
        have ht' : (⟨n - 2, ht0⟩ : Fin n) = (⟨(c + 1) + 2 * len4 - 1, by omega⟩ : Fin n) := by
          apply Fin.ext
          simpa [htw4eq]
        have htrans :=
          (Adj3Eval_flatMap_pairs_transport_pred (n := n) (hn5 := hn5) (hn3 := hn3)
            (start := c + 1) (len := len4) (hstart := hstart) (hx := hx'))
        simpa [w4, seg4Nat, ht'] using htrans
      have hcEvenEq : 2 * (c / 2) = c := Nat.two_mul_div_two_of_even hcEven
      have hw3 : (Adj3Eval n hn3 w3) (⟨c, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
        have hx3 : 0 + 2 * (c / 2) < n := by
          have : c < n := lt_of_lt_of_le hcLt (by omega)
          simpa [hcEvenEq] using this
        have ht' : (⟨c, by omega⟩ : Fin n) = (⟨0 + 2 * (c / 2), hx3⟩ : Fin n) := by
          apply Fin.ext
          simpa [hcEvenEq]
        have htrans :=
          (Adj3Eval_range2_transport (n := n) (hn3 := hn3) (start := 0) (len := c / 2) (hx := hx3))
        simpa [w3, seg3Nat, ht'] using htrans
      have hxlt : x < n - 2 := by
        rw [hx]
        omega
      have hix : (Fin.ofNat' (n - 2) x) = (⟨x, hxlt⟩ : Fin (n - 2)) := by
        simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) x hxlt)
      have hxfix : (adj3Perm n hn3 (Fin.ofNat' (n - 2) x)) (⟨0, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
        have hj0 : (⟨0, by omega⟩ : Fin n) ≠ adj3Pos0 n hn3 (⟨x, hxlt⟩ : Fin (n - 2)) := by
          intro h
          have := congrArg Fin.val h
          simp [adj3Pos0] at this
          omega
        have hj1 : (⟨0, by omega⟩ : Fin n) ≠ adj3Pos1 n hn3 (⟨x, hxlt⟩ : Fin (n - 2)) := by
          intro h
          have hval : (0 : ℕ) = x + 1 := by
            simpa [adj3Pos1] using congrArg Fin.val h
          omega
        have hj2 : (⟨0, by omega⟩ : Fin n) ≠ adj3Pos2 n hn3 (⟨x, hxlt⟩ : Fin (n - 2)) := by
          intro h
          have hval : (0 : ℕ) = x + 2 := by
            simpa [adj3Pos2] using congrArg Fin.val h
          omega
        simpa [hix] using
          (adj3Perm_apply_of_ne (n := n) (hn := hn3) (i := Fin.ofNat' (n - 2) x) (j := ⟨0, by omega⟩)
            (hj0 := by simpa [hix] using hj0)
            (hj1 := by simpa [hix] using hj1)
            (hj2 := by simpa [hix] using hj2))
      have hwx3 : (Adj3Eval n hn3 (Fin.ofNat' (n - 2) x :: w3)) (⟨c, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
        rw [Adj3Eval_cons]
        simp [Equiv.Perm.mul_def, hw3, hxfix]
      have hw1 : (Adj3Eval n hn3 w1) (⟨0, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := by
        have hx1 : 0 + 2 * (c / 2 + 1) < n := by
          simpa using (seg1_len_bound_lt n c hn5 (by omega : c ≤ n - 4))
        have hval := (Adj3Eval_range2_actionVal (n := n) (hn3 := hn3) (start := 0) (len := c / 2 + 1) (t := 0)
            (hx := hx1) (ht := by omega))
        have : range2ActionVal 0 (c / 2 + 1) 0 = 1 := by
          simp [range2ActionVal]
        apply Fin.ext
        simpa [w1, seg1Nat, this] using hval
      have hassoc : w1 ++ (Fin.ofNat' (n - 2) x :: w3) ++ w4 = w1 ++ ((Fin.ofNat' (n - 2) x :: w3) ++ w4) := by
        simp [List.append_assoc]
      calc
        (Adj3Eval n hn3 (w1 ++ (Fin.ofNat' (n - 2) x :: w3) ++ w4)) (⟨n - 2, by omega⟩ : Fin n)
            = (Adj3Eval n hn3 w1)
                ((Adj3Eval n hn3 ((Fin.ofNat' (n - 2) x :: w3) ++ w4)) (⟨n - 2, by omega⟩ : Fin n)) := by
                simpa [hassoc] using (Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := w1)
                    (w2 := (Fin.ofNat' (n - 2) x :: w3) ++ w4) (x := (⟨n - 2, by omega⟩ : Fin n)))
        _ = (Adj3Eval n hn3 w1)
                ((Adj3Eval n hn3 (Fin.ofNat' (n - 2) x :: w3)) ((Adj3Eval n hn3 w4) (⟨n - 2, by omega⟩ : Fin n))) := by
                simpa using (Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := (Fin.ofNat' (n - 2) x :: w3))
                    (w2 := w4) (x := (⟨n - 2, by omega⟩ : Fin n)))
        _ = (Adj3Eval n hn3 w1) ((Adj3Eval n hn3 (Fin.ofNat' (n - 2) x :: w3)) (⟨c, by omega⟩ : Fin n)) := by
                simpa [hw4]
        _ = (Adj3Eval n hn3 w1) (⟨0, by omega⟩ : Fin n) := by
                simpa [hwx3]
        _ = (⟨1, by omega⟩ : Fin n) := by
                simpa [hw1]
    · -- odd n
      have hn1 : n % 2 = 1 := by
        have h01 := Nat.mod_two_eq_zero_or_one n
        cases h01 with
        | inl h0 => cases hnEven h0
        | inr h1 => exact h1
      have hnOdd : Odd n := (Nat.odd_iff.2 hn1)
      have hEven_n3 : Even (n - 3) := Nat.Odd.sub_odd hnOdd (by decide : Odd 3)
      let c : ℕ := if s.1 % 2 = 0 then s.1 + 1 else s.1
      let x : ℕ := if s.1 % 2 = 0 then c else c + 1
      have hx : x = s.1 + 1 := by
        by_cases hs : s.1 % 2 = 0
        · simp [x, c, hs]
        · have hs1 : s.1 % 2 = 1 := by
            have h01 := Nat.mod_two_eq_zero_or_one s.1
            cases h01 with
            | inl h0 => cases hs h0
            | inr h1 => exact h1
          simp [x, c, hs, hs1]
      have hcOdd : Odd c := by
        by_cases hs : s.1 % 2 = 0
        · have hsEven : Even s.1 := (Nat.even_iff.2 hs)
          have : Odd (s.1 + 1) := hsEven.add_one
          simpa [c, hs] using this
        · have hs1 : s.1 % 2 = 1 := by
            have h01 := Nat.mod_two_eq_zero_or_one s.1
            cases h01 with
            | inl h0 => cases hs h0
            | inr h1 => exact h1
          have hsOdd : Odd s.1 := (Nat.odd_iff.2 hs1)
          simpa [c, hs] using hsOdd
      have hcLe : c ≤ n - 3 := by
        by_cases hs : s.1 % 2 = 0
        · have : s.1 + 1 ≤ n - 3 := Nat.succ_le_of_lt s.isLt
          simpa [c, hs] using this
        · simpa [c, hs] using (Nat.le_of_lt s.isLt)
      have hcNe : c ≠ n - 3 := by
        intro h
        have : Even c := by simpa [h] using hEven_n3
        have hcNotEven : ¬Even c := (Nat.not_even_iff_odd).2 hcOdd
        exact hcNotEven this
      have hcLt : c < n - 3 := lt_of_le_of_ne hcLe hcNe
      have hc1 : c + 1 ≤ n - 3 := Nat.succ_le_of_lt hcLt
      let len1 : ℕ := (c - 1) / 2
      let seg1Nat : List ℕ := (List.range' 1 len1 2).flatMap (fun k => [k, k - 1])
      let len2 : ℕ := (n - 3 - (c + 1)) / 2 + 1
      let seg5Nat : List ℕ := (List.range' (c + 1) len2 2).flatMap (fun e => [e, e - 1])
      have hNat : GadgetGWordNat n hn5 s = seg1Nat ++ [c, x, c - 1] ++ seg5Nat := by
        simp [GadgetGWordNat, hnEven, c, x, len1, seg1Nat, len2, seg5Nat, hc1]
      have hG : GadgetGWord n hn5 s = (seg1Nat ++ [c, x, c - 1] ++ seg5Nat).map (fun j => Fin.ofNat' (n - 2) j) := by
        simp [GadgetGWord, hNat]
      let w1 : Adj3Word n := seg1Nat.map (fun j => Fin.ofNat' (n - 2) j)
      let w5 : Adj3Word n := seg5Nat.map (fun j => Fin.ofNat' (n - 2) j)
      let wMid : Adj3Word n := ([c, x, c - 1] : List ℕ).map (fun j => Fin.ofNat' (n - 2) j)
      have hmap : (seg1Nat ++ [c, x, c - 1] ++ seg5Nat).map (fun j => Fin.ofNat' (n - 2) j) = w1 ++ wMid ++ w5 := by
        simp [w1, w5, wMid, List.map_append]
      rw [hG, hmap]
      have ht0 : n - 2 < n := by omega
      have hx' : (c + 1) + 2 * len2 < n := by
        simpa [len2] using (seg4_len_bound_lt n c hc1)
      have htw5eq : n - 2 = (c + 1) + 2 * len2 - 1 := by
        have hc1Even : Even (c + 1) := hcOdd.add_one
        have hdEven : Even (n - 3 - (c + 1)) := by
          exact Even.tsub hEven_n3 hc1Even
        have h2d : 2 * ((n - 3 - (c + 1)) / 2) = (n - 3 - (c + 1)) := Nat.two_mul_div_two_of_even hdEven
        have h2d' : (n - 3 - (c + 1)) = 2 * ((n - 3 - (c + 1)) / 2) := by
          simpa using h2d.symm
        have hadd : (c + 1) + (n - 3 - (c + 1)) = n - 3 := by
          simpa using (add_tsub_cancel_of_le hc1)
        dsimp [len2]
        calc
          n - 2 = (n - 3) + 1 := by omega
          _ = ((c + 1) + (n - 3 - (c + 1))) + 1 := by simpa [hadd]
          _ = (c + 1) + (n - 3 - (c + 1)) + 1 := by omega
          _ = (c + 1) + (2 * ((n - 3 - (c + 1)) / 2)) + 1 := by
                simpa using (congrArg (fun t => (c + 1) + t + 1) h2d')
          _ = (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1) - 1 := by omega
      have hw5 : (Adj3Eval n hn3 w5) (⟨n - 2, ht0⟩ : Fin n) = (⟨c, by omega⟩ : Fin n) := by
        have hstart : 1 ≤ c + 1 := by omega
        have ht' : (⟨n - 2, ht0⟩ : Fin n) = (⟨(c + 1) + 2 * len2 - 1, by omega⟩ : Fin n) := by
          apply Fin.ext
          simpa [htw5eq]
        have htrans :=
          (Adj3Eval_flatMap_pairs_transport_pred (n := n) (hn5 := hn5) (hn3 := hn3)
            (start := c + 1) (len := len2) (hstart := hstart) (hx := hx'))
        simpa [w5, seg5Nat, ht'] using htrans
      have hc_lt_n2 : c < n - 2 := by omega
      have hx_lt_n2 : x < n - 2 := by
        rw [hx]
        omega
      have hcm1_lt_n2 : c - 1 < n - 2 := by omega
      have hfc : Fin.ofNat' (n - 2) c = (⟨c, hc_lt_n2⟩ : Fin (n - 2)) := by
        simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) c hc_lt_n2)
      have hfx : Fin.ofNat' (n - 2) x = (⟨x, hx_lt_n2⟩ : Fin (n - 2)) := by
        simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) x hx_lt_n2)
      have hfcm1 : Fin.ofNat' (n - 2) (c - 1) = (⟨c - 1, hcm1_lt_n2⟩ : Fin (n - 2)) := by
        simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) (c - 1) hcm1_lt_n2)
      have hc_lt_n : c < n := lt_trans hc_lt_n2 (by omega)
      have hc1_lt_n : c + 1 < n := by
        have : c + 1 ≤ n - 3 := Nat.succ_le_of_lt hcLt
        exact lt_of_le_of_lt this (by omega)
      have hc2_lt_n : c + 2 < n := by
        have : c + 2 < n - 1 := by omega
        exact lt_trans this (by omega)
      let fc : Fin n := ⟨c, hc_lt_n⟩
      let fc1 : Fin n := ⟨c + 1, hc1_lt_n⟩
      let fc2 : Fin n := ⟨c + 2, hc2_lt_n⟩
      have hmid : (Adj3Eval n hn3 wMid) fc = fc := by
        have hwMid' : wMid = [⟨c, hc_lt_n2⟩, ⟨x, hx_lt_n2⟩, ⟨c - 1, hcm1_lt_n2⟩] := by
          simp [wMid, hfc, hfx, hfcm1]
        rw [hwMid']
        rw [Adj3Eval_cons]
        have hpair : Adj3Eval n hn3 [⟨x, hx_lt_n2⟩, ⟨c - 1, hcm1_lt_n2⟩] =
            adj3Perm n hn3 ⟨x, hx_lt_n2⟩ * adj3Perm n hn3 ⟨c - 1, hcm1_lt_n2⟩ := by
          simpa using (Adj3Eval_pair (n := n) (hn := hn3) (i := ⟨x, hx_lt_n2⟩) (j := ⟨c - 1, hcm1_lt_n2⟩))
        have hcpos : 1 ≤ c := Nat.succ_le_of_lt (hcOdd.pos)
        have hpos2cm1 : adj3Pos2 n hn3 ⟨c - 1, hcm1_lt_n2⟩ = fc1 := by
          apply Fin.ext
          have : c - 1 + 2 = c + 1 := by omega
          simp [adj3Pos2, fc1, this]
        have heq1 : fc = adj3Pos1 n hn3 ⟨c - 1, hcm1_lt_n2⟩ := by
          apply Fin.ext
          have : c - 1 + 1 = c := Nat.sub_add_cancel hcpos
          simp [adj3Pos1, fc, this]
        have hstep1 : (adj3Perm n hn3 ⟨c - 1, hcm1_lt_n2⟩) fc = fc1 := by
          simpa [heq1, hpos2cm1] using
            (adj3Perm_apply_pos1 (n := n) (hn := hn3) (i := ⟨c - 1, hcm1_lt_n2⟩))
        have hstep2 : (adj3Perm n hn3 ⟨x, hx_lt_n2⟩) fc1 = fc2 := by
          by_cases hs : s.1 % 2 = 0
          · have hxEq : x = c := by simp [x, c, hs]
            have hixEq : (⟨x, hx_lt_n2⟩ : Fin (n - 2)) = ⟨c, hc_lt_n2⟩ := by
              ext
              simpa [hxEq]
            have hpos2c : adj3Pos2 n hn3 ⟨c, hc_lt_n2⟩ = fc2 := by
              ext
              simp [adj3Pos2, fc2]
            have heq : fc1 = adj3Pos1 n hn3 ⟨c, hc_lt_n2⟩ := by
              ext
              simp [adj3Pos1, fc1]
            simpa [hixEq, heq, hpos2c] using
              (adj3Perm_apply_pos1 (n := n) (hn := hn3) (i := ⟨c, hc_lt_n2⟩))
          · have hs1 : s.1 % 2 = 1 := by
              have h01 := Nat.mod_two_eq_zero_or_one s.1
              cases h01 with
              | inl h0 => cases hs h0
              | inr h1 => exact h1
            have hxEq : x = c + 1 := by simp [x, c, hs, hs1]
            have hc1_lt_n2 : c + 1 < n - 2 := by
              simpa [hxEq] using hx_lt_n2
            have hixEq : (⟨x, hx_lt_n2⟩ : Fin (n - 2)) = ⟨c + 1, hc1_lt_n2⟩ := by
              ext
              simpa [hxEq]
            have hpos1c1 : adj3Pos1 n hn3 ⟨c + 1, hc1_lt_n2⟩ = fc2 := by
              ext
              simp [adj3Pos1, fc2]
            have heq : fc1 = adj3Pos0 n hn3 ⟨c + 1, hc1_lt_n2⟩ := by
              ext
              simp [adj3Pos0, fc1]
            simpa [hixEq, heq, hpos1c1] using
              (adj3Perm_apply_pos0 (n := n) (hn := hn3) (i := ⟨c + 1, hc1_lt_n2⟩))
        have hstep3 : (adj3Perm n hn3 ⟨c, hc_lt_n2⟩) fc2 = fc := by
          have heq : fc2 = adj3Pos2 n hn3 ⟨c, hc_lt_n2⟩ := by
            ext
            simp [adj3Pos2, fc2]
          simpa [heq] using
            (adj3Perm_apply_pos2 (n := n) (hn := hn3) (i := ⟨c, hc_lt_n2⟩))
        have : (Adj3Eval n hn3 [⟨x, hx_lt_n2⟩, ⟨c - 1, hcm1_lt_n2⟩]) fc = fc2 := by
          rw [hpair]
          simp [Equiv.Perm.mul_def, hstep1, hstep2]
        simp [Equiv.Perm.mul_def, this, hstep3]
      have hc1even : Even (c - 1) := Nat.Odd.sub_odd hcOdd (by decide : Odd 1)
      have h2c : 2 * ((c - 1) / 2) = c - 1 := Nat.two_mul_div_two_of_even hc1even
      have hlen1eq : c = 1 + 2 * len1 := by
        dsimp [len1]
        have : 2 * ((c - 1) / 2) = c - 1 := h2c
        omega
      have hw1 : (Adj3Eval n hn3 w1) fc = (⟨1, by omega⟩ : Fin n) := by
        have hx1 : 1 + 2 * len1 < n := by
          have : c < n := hc_lt_n
          simpa [hlen1eq] using this
        have ht' : fc = (⟨1 + 2 * len1, hx1⟩ : Fin n) := by
          apply Fin.ext
          simpa [hlen1eq, fc]
        have htrans :=
          (Adj3Eval_flatMap_pairs_transport (n := n) (hn5 := hn5) (hn3 := hn3)
            (start := 1) (len := len1) (hstart := by omega) (hx := hx1))
        simpa [w1, seg1Nat, ht'] using htrans
      have hassoc : w1 ++ wMid ++ w5 = w1 ++ (wMid ++ w5) := by simp [List.append_assoc]
      calc
        (Adj3Eval n hn3 (w1 ++ wMid ++ w5)) (⟨n - 2, ht0⟩ : Fin n)
            = (Adj3Eval n hn3 w1) ((Adj3Eval n hn3 (wMid ++ w5)) (⟨n - 2, ht0⟩ : Fin n)) := by
                simpa [hassoc] using (Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := w1)
                  (w2 := wMid ++ w5) (x := (⟨n - 2, ht0⟩ : Fin n)))
        _ = (Adj3Eval n hn3 w1) ((Adj3Eval n hn3 wMid) ((Adj3Eval n hn3 w5) (⟨n - 2, ht0⟩ : Fin n))) := by
                simpa using (Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := wMid) (w2 := w5)
                  (x := (⟨n - 2, ht0⟩ : Fin n)))
        _ = (Adj3Eval n hn3 w1) ((Adj3Eval n hn3 wMid) fc) := by
                simpa [hw5, fc]
        _ = (Adj3Eval n hn3 w1) fc := by
                simpa [hmid]
        _ = (⟨1, by omega⟩ : Fin n) := by
                simpa [hw1]
  
