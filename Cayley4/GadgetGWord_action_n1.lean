import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Eval_append_apply
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_flatMap_pairs_actionVal
import Cayley4.Adj3Eval_flatMap_pairs_transport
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

lemma _h81803_adj3Perm_ofNat'_fix_of_lt (n : ℕ) (hn : 3 ≤ n) {j x : ℕ} [NeZero (n - 2)]
    (hj : j < n - 2) (hx : x < n) (hlt : x < j) :
    adj3Perm n hn (Fin.ofNat' (n - 2) j) (⟨x, hx⟩ : Fin n) = (⟨x, hx⟩ : Fin n) := by
  classical
  have hx0 : (⟨x, hx⟩ : Fin n) ≠ adj3Pos0 n hn (Fin.ofNat' (n - 2) j) := by
    intro h
    have hval := congrArg Fin.val h
    have hxj : x = j := by
      simpa [adj3Pos0, Fin.ofNat', Nat.mod_eq_of_lt hj] using hval
    have : j < j := by simpa [hxj] using hlt
    exact (Nat.lt_irrefl _ this)
  have hx1 : (⟨x, hx⟩ : Fin n) ≠ adj3Pos1 n hn (Fin.ofNat' (n - 2) j) := by
    intro h
    have hval := congrArg Fin.val h
    have hxj : x = j + 1 := by
      simpa [adj3Pos1, Fin.ofNat', Nat.mod_eq_of_lt hj] using hval
    have : j + 1 < j := by simpa [hxj] using hlt
    exact (Nat.not_lt_of_ge (Nat.le_succ j)) this
  have hx2 : (⟨x, hx⟩ : Fin n) ≠ adj3Pos2 n hn (Fin.ofNat' (n - 2) j) := by
    intro h
    have hval := congrArg Fin.val h
    have hxj : x = j + 2 := by
      simpa [adj3Pos2, Fin.ofNat', Nat.mod_eq_of_lt hj] using hval
    have : j + 2 < j := by simpa [hxj] using hlt
    exact (Nat.not_lt_of_ge (Nat.le_add_right j 2)) this
  simp [adj3Perm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hx0, hx1, hx2]


theorem GadgetGWord_action_n1 (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) :
  (Adj3Eval n (by omega) (GadgetGWord n hn5 s)) (⟨n - 1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
    classical
    haveI : NeZero (n - 2) := ⟨by omega⟩
    have hn3 : 3 ≤ n := by omega
    simp [GadgetGWord]
    by_cases hnEven : n % 2 = 0
    ·
      simp [GadgetGWordNat, hnEven]
      set c : ℕ := if s.1 % 2 = 0 then s.1 else s.1 + 1 with hc
      set x : ℕ := if s.1 % 2 = 1 then c else c + 1 with hx
      have hc1 : c + 1 ≤ n - 3 := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have : c = s.1 := by simp [c, hc, hs0]
          omega
        · have : c = s.1 + 1 := by simp [c, hc, hs1]
          omega
      let len4 : ℕ := (n - 3 - (c + 1)) / 2 + 1
      let seg1 : Adj3Word n := (List.range' 0 (c / 2 + 1) 2).map (fun j => Fin.ofNat' (n - 2) j)
      let seg3 : Adj3Word n := (List.range' 0 (c / 2) 2).map (fun j => Fin.ofNat' (n - 2) j)
      let seg4 : Adj3Word n :=
        ((List.range' (c + 1) len4 2).flatMap (fun j => [j, j - 1])).map (fun j => Fin.ofNat' (n - 2) j)
  
      let xn1 : Fin n := (⟨n - 1, by omega⟩ : Fin n)
      let ystart : Fin n := (⟨c + 1, by omega⟩ : Fin n)
  
      have hc_even : Even c := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have : Even s.1 := (Nat.even_iff).2 hs0
          simpa [c, hc, hs0] using this
        · have : Odd s.1 := (Nat.odd_iff).2 hs1
          have : Even (s.1 + 1) := this.add_one
          simpa [c, hc, hs1] using this
      have hstart_odd : Odd (c + 1) := (Even.add_one hc_even)
      have hOdd_n3 : Odd (n - 3) := by
        have hEvenN : Even n := (Nat.even_iff).2 hnEven
        exact Nat.Even.sub_odd (by omega) hEvenN (by decide : Odd 3)
      have hd_even : Even (n - 3 - (c + 1)) := Nat.Odd.sub_odd hOdd_n3 hstart_odd
      have h2d : 2 * ((n - 3 - (c + 1)) / 2) = (n - 3 - (c + 1)) :=
        Nat.two_mul_div_two_of_even hd_even
  
      have hboundary : (c + 1) + 2 * len4 = n - 1 := by
        dsimp [len4]
        have : (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1) = (n - 3) + 2 := by
          calc
            (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1)
                = (c + 1) + (2 * ((n - 3 - (c + 1)) / 2) + 2) := by
                    simp [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = (c + 1) + ((n - 3 - (c + 1)) + 2) := by
                    simp [h2d, Nat.add_assoc]
            _ = ((n - 3 - (c + 1)) + (c + 1)) + 2 := by
                    ac_rfl
            _ = (n - 3) + 2 := by
                    simp [Nat.sub_add_cancel hc1]
        have hncalc : (n - 3) + 2 = n - 1 := by omega
        simpa [this, hncalc]
  
      have hx4 : (c + 1) + 2 * len4 < n := by
        have : n - 1 < n := by omega
        simpa [hboundary] using this
  
      have hseg4 : (Adj3Eval n hn3 seg4) xn1 = ystart := by
        have hfin : (⟨(c + 1) + 2 * len4, hx4⟩ : Fin n) = xn1 := by
          ext
          simpa [xn1, hboundary]
        have htrans : (Adj3Eval n hn3 seg4) (⟨(c + 1) + 2 * len4, hx4⟩ : Fin n)
              = (⟨c + 1, lt_of_le_of_lt (Nat.le_add_right (c + 1) (2 * len4)) hx4⟩ : Fin n) := by
          simpa [seg4] using
            (Adj3Eval_flatMap_pairs_transport (n := n) (hn5 := hn5) (hn3 := hn3)
              (start := c + 1) (len := len4) (hstart := by omega) (hx := hx4))
        have hout : (⟨c + 1, lt_of_le_of_lt (Nat.le_add_right (c + 1) (2 * len4)) hx4⟩ : Fin n) = ystart := by
          ext
          rfl
        simpa [hfin] using (htrans.trans hout)
  
      have h2c : 2 * (c / 2) = c := Nat.two_mul_div_two_of_even hc_even
  
      have hx3 : 0 + 2 * (c / 2) < n := by
        have : c < n := by omega
        simpa [h2c] using this
      have ht3 : c + 1 < n := by omega
      have hseg3_val : ((Adj3Eval n hn3 seg3) ystart).1 = c + 1 := by
        have hne : c + 1 ≠ 2 * (c / 2) := by
          simpa [h2c] using (by omega : c + 1 ≠ c)
        have hlt : ¬(c + 1 < 2 * (c / 2)) := by
          simpa [h2c] using (by omega : ¬(c + 1 < c))
        have hconj : ¬(0 ≤ c + 1 ∧ c + 1 < 2 * (c / 2)) := by
          intro h
          exact hlt h.2
        have hact : range2ActionVal 0 (c / 2) (c + 1) = c + 1 := by
          simp [range2ActionVal, hne, hconj, hlt]
        simpa [seg3, hact] using
          (Adj3Eval_range2_actionVal (n := n) (hn3 := hn3) (start := 0) (len := c / 2) (t := c + 1)
            (hx := hx3) (ht := ht3))
      have hseg3 : (Adj3Eval n hn3 seg3) ystart = ystart := by
        apply Fin.ext
        simpa [ystart] using hseg3_val
  
      have hxlt : x < n - 2 := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have hx' : x = c + 1 := by simp [x, hx, hs0]
          have : c + 1 < n - 2 := by omega
          simpa [hx'] using this
        · have hx' : x = c := by simp [x, hx, hs1]
          have : c < n - 2 := by omega
          simpa [hx'] using this
      let ix : Fin (n - 2) := (⟨x, hxlt⟩ : Fin (n - 2))
      have hix' : Fin.ofNat' (n - 2) x = ix := by
        simpa [ix] using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) x hxlt)
      let zmid : Fin n := (⟨c + 2, by omega⟩ : Fin n)
      have hxstep : adj3Perm n hn3 ix ystart = zmid := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have hx' : x = c + 1 := by simp [x, hx, hs0]
          have hypos : ystart = adj3Pos0 n hn3 ix := by
            apply Fin.ext
            simp [ystart, adj3Pos0, ix, hx']
          have hzpos : zmid = adj3Pos1 n hn3 ix := by
            apply Fin.ext
            simp [zmid, adj3Pos1, ix, hx']
          simpa [hypos, hzpos] using (adj3Perm_apply_pos0 n hn3 ix)
        · have hx' : x = c := by simp [x, hx, hs1]
          have hypos : ystart = adj3Pos1 n hn3 ix := by
            apply Fin.ext
            simp [ystart, adj3Pos1, ix, hx']
          have hzpos : zmid = adj3Pos2 n hn3 ix := by
            apply Fin.ext
            simp [zmid, adj3Pos2, ix, hx']
          simpa [hypos, hzpos] using (adj3Perm_apply_pos1 n hn3 ix)
  
      have hbound1 : 0 + 2 * (c / 2 + 1) = c + 2 := by
        simp [Nat.mul_add, h2c, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      have hx1 : 0 + 2 * (c / 2 + 1) < n := by
        have : c + 2 < n := by omega
        simpa [hbound1] using this
      have hseg1 : (Adj3Eval n hn3 seg1) zmid = (⟨0, by omega⟩ : Fin n) := by
        have htrans : (Adj3Eval n hn3 seg1) (⟨0 + 2 * (c / 2 + 1), hx1⟩ : Fin n)
            = (⟨0, lt_of_le_of_lt (Nat.le_add_right 0 (2 * (c / 2 + 1))) hx1⟩ : Fin n) := by
          simpa [seg1] using
            (Adj3Eval_range2_transport (n := n) (hn3 := hn3) (start := 0) (len := c / 2 + 1) (hx := hx1))
        have hin : zmid = (⟨0 + 2 * (c / 2 + 1), hx1⟩ : Fin n) := by
          apply Fin.ext
          simpa [zmid, hbound1]
        have hout : (⟨0, lt_of_le_of_lt (Nat.le_add_right 0 (2 * (c / 2 + 1))) hx1⟩ : Fin n)
            = (⟨0, by omega⟩ : Fin n) := by
          ext
          rfl
        rw [hin]
        exact htrans.trans hout
  
      have hmain : (Adj3Eval n hn3 ((seg1 ++ (Fin.ofNat' (n - 2) x :: seg3)) ++ seg4)) xn1 = (⟨0, by omega⟩ : Fin n) := by
        rw [Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := seg1 ++ (Fin.ofNat' (n - 2) x :: seg3)) (w2 := seg4)
          (x := xn1)]
        rw [hseg4]
        rw [Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := seg1) (w2 := (Fin.ofNat' (n - 2) x :: seg3))
          (x := ystart)]
        have hmid : (Adj3Eval n hn3 (Fin.ofNat' (n - 2) x :: seg3)) ystart = zmid := by
          simpa [Adj3Eval_cons, Equiv.Perm.mul_apply, hseg3, hix'] using hxstep
        simpa [hmid] using hseg1
  
      simpa [seg1, seg3, seg4, len4, hc1, List.append_assoc, xn1] using hmain
  
    ·
      simp [GadgetGWordNat, hnEven]
      set c : ℕ := if s.1 % 2 = 0 then s.1 + 1 else s.1 with hc
      set x : ℕ := if s.1 % 2 = 0 then c else c + 1 with hx
      have hc1 : c + 1 ≤ n - 3 := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have : c = s.1 + 1 := by simp [c, hc, hs0]
          omega
        · have : c = s.1 := by simp [c, hc, hs1]
          omega
      let len1 : ℕ := (c - 1) / 2
      let len2 : ℕ := (n - 3 - (c + 1)) / 2 + 1
      let seg1 : Adj3Word n :=
        ((List.range' 1 len1 2).flatMap (fun k => [k, k - 1])).map (fun j => Fin.ofNat' (n - 2) j)
      let seg5 : Adj3Word n :=
        ((List.range' (c + 1) len2 2).flatMap (fun e => [e, e - 1])).map (fun j => Fin.ofNat' (n - 2) j)
      let mid : Adj3Word n := [Fin.ofNat' (n - 2) c, Fin.ofNat' (n - 2) x, Fin.ofNat' (n - 2) (c - 1)]
  
      let xn1 : Fin n := (⟨n - 1, by omega⟩ : Fin n)
      let ystart : Fin n := (⟨c + 1, by omega⟩ : Fin n)
      let tcm1 : Fin n := (⟨c - 1, by omega⟩ : Fin n)
  
      have hnmod1 : n % 2 = 1 := by
        have h01 := Nat.mod_two_eq_zero_or_one n
        rcases h01 with h0 | h1
        · exact (False.elim (hnEven h0))
        · exact h1
      have hOddN : Odd n := (Nat.odd_iff).2 hnmod1
      have hEven_n3 : Even (n - 3) := Nat.Odd.sub_odd hOddN (by decide : Odd 3)
  
      have hc_odd : Odd c := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have hsEven : Even s.1 := (Nat.even_iff).2 hs0
          have : Odd (s.1 + 1) := (Even.add_one hsEven)
          simpa [c, hc, hs0] using this
        · have : Odd s.1 := (Nat.odd_iff).2 hs1
          simpa [c, hc, hs1] using this
      have hstart_even : Even (c + 1) := (Odd.add_one hc_odd)
  
      have hd_even : Even (n - 3 - (c + 1)) := Even.tsub hEven_n3 hstart_even
      have h2d : 2 * ((n - 3 - (c + 1)) / 2) = (n - 3 - (c + 1)) :=
        Nat.two_mul_div_two_of_even hd_even
  
      have hboundary : (c + 1) + 2 * len2 = n - 1 := by
        dsimp [len2]
        have : (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1) = (n - 3) + 2 := by
          calc
            (c + 1) + 2 * ((n - 3 - (c + 1)) / 2 + 1)
                = (c + 1) + (2 * ((n - 3 - (c + 1)) / 2) + 2) := by
                    simp [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            _ = (c + 1) + ((n - 3 - (c + 1)) + 2) := by
                    simp [h2d, Nat.add_assoc]
            _ = ((n - 3 - (c + 1)) + (c + 1)) + 2 := by
                    ac_rfl
            _ = (n - 3) + 2 := by
                    simp [Nat.sub_add_cancel hc1]
        have hncalc : (n - 3) + 2 = n - 1 := by omega
        simpa [this, hncalc]
  
      have hx5 : (c + 1) + 2 * len2 < n := by
        have : n - 1 < n := by omega
        simpa [hboundary] using this
  
      have hseg5 : (Adj3Eval n hn3 seg5) xn1 = ystart := by
        have hfin : (⟨(c + 1) + 2 * len2, hx5⟩ : Fin n) = xn1 := by
          ext
          simpa [xn1, hboundary]
        have htrans : (Adj3Eval n hn3 seg5) (⟨(c + 1) + 2 * len2, hx5⟩ : Fin n)
            = (⟨c + 1, lt_of_le_of_lt (Nat.le_add_right (c + 1) (2 * len2)) hx5⟩ : Fin n) := by
          simpa [seg5] using
            (Adj3Eval_flatMap_pairs_transport (n := n) (hn5 := hn5) (hn3 := hn3)
              (start := c + 1) (len := len2) (hstart := by omega) (hx := hx5))
        have hout : (⟨c + 1, lt_of_le_of_lt (Nat.le_add_right (c + 1) (2 * len2)) hx5⟩ : Fin n) = ystart := by
          ext
          rfl
        simpa [hfin] using (htrans.trans hout)
  
      have hc_lt : c < n - 2 := by omega
      have hx_lt : x < n - 2 := by
        rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
        · have hx' : x = c := by simp [x, hx, hs0]
          simpa [hx'] using hc_lt
        · have hx' : x = c + 1 := by simp [x, hx, hs1]
          have : c + 1 < n - 2 := by omega
          simpa [hx'] using this
      have hcm1_lt : c - 1 < n - 2 := by omega
  
      let icm1 : Fin (n - 2) := (⟨c - 1, hcm1_lt⟩ : Fin (n - 2))
      have hicm1 : Fin.ofNat' (n - 2) (c - 1) = icm1 := by
        simpa [icm1] using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) (c - 1) hcm1_lt)
  
      have hperm_cm1 : adj3Perm n hn3 icm1 ystart = tcm1 := by
        have hcpos : 1 ≤ c := by omega
        have hval : (c + 1) = (c - 1) + 2 := by
          calc
            c + 1 = (c - 1 + 1) + 1 := by
              simp [Nat.sub_add_cancel hcpos, Nat.add_assoc]
            _ = (c - 1) + 2 := by omega
        have hypos : ystart = adj3Pos2 n hn3 icm1 := by
          apply Fin.ext
          simpa [ystart, adj3Pos2, icm1, hval]
        have hzpos : tcm1 = adj3Pos0 n hn3 icm1 := by
          apply Fin.ext
          simp [tcm1, adj3Pos0, icm1]
        simpa [hypos, hzpos] using (adj3Perm_apply_pos2 n hn3 icm1)
  
      have hperm_cm1' : adj3Perm n hn3 (Fin.ofNat' (n - 2) (c - 1)) ystart = tcm1 := by
        simpa [hicm1] using hperm_cm1
  
      have hfix_x : adj3Perm n hn3 (Fin.ofNat' (n - 2) x) tcm1 = tcm1 := by
        have hxfin : c - 1 < n := by omega
        have hlt : c - 1 < x := by
          rcases Nat.mod_two_eq_zero_or_one s.1 with hs0 | hs1
          · have hx' : x = c := by simp [x, hx, hs0]
            simpa [hx'] using (by omega : c - 1 < c)
          · have hx' : x = c + 1 := by simp [x, hx, hs1]
            simpa [hx'] using (by omega : c - 1 < c + 1)
        simpa [tcm1] using
          (_h81803_adj3Perm_ofNat'_fix_of_lt (n := n) (hn := hn3) (j := x) (x := c - 1)
            (hj := hx_lt) (hx := hxfin) (hlt := hlt))
  
      have hfix_c : adj3Perm n hn3 (Fin.ofNat' (n - 2) c) tcm1 = tcm1 := by
        have hxfin : c - 1 < n := by omega
        have hlt : c - 1 < c := by omega
        simpa [tcm1] using
          (_h81803_adj3Perm_ofNat'_fix_of_lt (n := n) (hn := hn3) (j := c) (x := c - 1)
            (hj := hc_lt) (hx := hxfin) (hlt := hlt))
  
      have hmid : (Adj3Eval n hn3 mid) ystart = tcm1 := by
        rw [show mid = [Fin.ofNat' (n - 2) c, Fin.ofNat' (n - 2) x] ++ [Fin.ofNat' (n - 2) (c - 1)] by rfl]
        rw [Adj3Eval_append_apply (n := n) (hn3 := hn3)
          (w1 := [Fin.ofNat' (n - 2) c, Fin.ofNat' (n - 2) x])
          (w2 := [Fin.ofNat' (n - 2) (c - 1)]) (x := ystart)]
        have hsing : (Adj3Eval n hn3 [Fin.ofNat' (n - 2) (c - 1)]) ystart = tcm1 := by
          have : Adj3Eval n hn3 [Fin.ofNat' (n - 2) (c - 1)] = adj3Perm n hn3 (Fin.ofNat' (n - 2) (c - 1)) := by
            simpa using (Adj3Eval_singleton (n := n) (hn := hn3) (i := Fin.ofNat' (n - 2) (c - 1)))
          simpa [this] using hperm_cm1'
        rw [hsing]
        have hp : Adj3Eval n hn3 [Fin.ofNat' (n - 2) c, Fin.ofNat' (n - 2) x]
            = adj3Perm n hn3 (Fin.ofNat' (n - 2) c) * adj3Perm n hn3 (Fin.ofNat' (n - 2) x) := by
          simpa using (Adj3Eval_pair (n := n) (hn := hn3) (i := Fin.ofNat' (n - 2) c) (j := Fin.ofNat' (n - 2) x))
        simpa [hp, Equiv.Perm.mul_apply, hfix_x, hfix_c]
  
      have hcm1_even : Even (c - 1) := Nat.Odd.sub_odd hc_odd (by decide : Odd 1)
      have h2len1 : 2 * len1 = c - 1 := Nat.two_mul_div_two_of_even hcm1_even
      have hstart2 : 1 + 2 * len1 = c := by
        calc
          1 + 2 * len1 = 1 + (c - 1) := by simpa [h2len1]
          _ = c := by omega
      have hxS1 : 1 + 2 * len1 < n := by
        have : c < n := by omega
        simpa [hstart2] using this
      have htS1 : c - 1 < n := by omega
      have hseg1_val : ((Adj3Eval n hn3 seg1) tcm1).1 = 0 := by
        have hne : c - 1 ≠ c := by omega
        have hact : flatMapPairsActionVal 1 len1 (c - 1) = 0 := by
          simp [flatMapPairsActionVal, hstart2, hne]
        simpa [seg1, hact] using
          (Adj3Eval_flatMap_pairs_actionVal (n := n) (hn5 := hn5) (hn3 := hn3) (start := 1) (len := len1)
            (hstart := by omega) (hx := hxS1) (t := c - 1) (ht := htS1))
      have hseg1' : (Adj3Eval n hn3 seg1) tcm1 = (⟨0, by omega⟩ : Fin n) := by
        apply Fin.ext
        simpa using hseg1_val
  
      have hmain : (Adj3Eval n hn3 ((seg1 ++ mid) ++ seg5)) xn1 = (⟨0, by omega⟩ : Fin n) := by
        rw [Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := seg1 ++ mid) (w2 := seg5) (x := xn1)]
        rw [hseg5]
        rw [Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := seg1) (w2 := mid) (x := ystart)]
        rw [hmid]
        exact hseg1'
  
      simpa [seg1, seg5, mid, len1, len2, hc1, List.append_assoc, xn1] using hmain
  
