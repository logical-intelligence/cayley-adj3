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
import Cayley4.adj3Perm_apply_val
import Cayley4.adj3Perm_apply_val_nat
import Cayley4.adj3Perm_gadget4
import Cayley4.adj3Perm_gadget4_rev
import Cayley4.adj3Pos0
import Cayley4.adj3Pos0_val
import Cayley4.adj3Pos1
import Cayley4.adj3Pos1_val
import Cayley4.adj3Pos2
import Cayley4.adj3Pos2_val
import Cayley4.flatMapPairsActionVal
import Cayley4.flatMapPairsActionVal_eq_add2_of_mem
import Cayley4.flatMapPairsActionVal_eq_self_of_gt
import Cayley4.flatMapPairsActionVal_eq_self_of_lt
import Cayley4.flatMapPairsActionVal_eq_self_of_lt_or_gt2
import Cayley4.gadgetIdx
import Cayley4.gadgetIdxVal
import Cayley4.gadget_c_def_ge
import Cayley4.gadget_c_def_le_succ
import Cayley4.gadget_c_even_even
import Cayley4.gadget_c_even_le
import Cayley4.gadget_len4_end_eq_nm1_even
import Cayley4.gadget_x_even_eq
import Cayley4.range'_one
import Cayley4.range2ActionVal
import Cayley4.range2ActionVal_eq_add1_of_mem
import Cayley4.range2ActionVal_eq_self_of_gt
import Cayley4.range2ActionVal_eq_self_of_lt
import Cayley4.range2ActionVal_eq_self_of_lt_or_gt
import Cayley4.seg1_len_bound_lt
import Cayley4.seg4_len_bound_lt
import Cayley4.sub4_add_one
import Cayley4.sub4_add_one_le_sub3_of_le
import Cayley4.sub_one_add_one_eq_of_pos
import Cayley4.two_mul_div_two_add_two_eq_of_even
import Cayley4.two_mul_div_two_add_two_le
import Cayley4.two_mul_div_two_le
import Cayley4.zero_add_two_mul_div_two_add_two_lt_of_even
import Cayley4.zero_add_two_mul_div_two_lt_of_even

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

theorem GadgetGWord_action_lt_even (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) (hnEven : n % 2 = 0) (hn3 : 3 ≤ n)
  (j : Fin n) (hj : j.1 < n - 2) :
  ((Adj3Eval n hn3 (GadgetGWord n hn5 s)) j).1 = gadgetIdxVal s.1 j.1 := by
    classical
    rcases j with ⟨t, ht⟩
    have ht2 : t < n - 2 := by
      simpa using hj
    change ((Adj3Eval n hn3 (GadgetGWord n hn5 s)) (⟨t, ht⟩ : Fin n)).1 = gadgetIdxVal s.1 t
  
    have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn5
    letI : NeZero (n - 2) := ⟨by omega⟩
  
    set c : ℕ := (if s.1 % 2 = 0 then s.1 else s.1 + 1) with hc
    set x : ℕ := (if s.1 % 2 = 1 then c else c + 1) with hx
  
    have hx' : x = s.1 + 1 := by
      simpa [hc, hx] using (gadget_x_even_eq (s := s.1))
  
    have hcEven : Even c := by
      simpa [hc] using gadget_c_even_even n hn5 hnEven s
  
    have hc_le : c ≤ n - 4 := by
      simpa [hc] using gadget_c_even_le n hn5 hnEven s
  
    have hc1 : c + 1 ≤ n - 3 := sub4_add_one_le_sub3_of_le n hn4 c hc_le
    have hc1Nat : (if s.1 % 2 = 0 then s.1 else s.1 + 1) + 1 ≤ n - 3 := by
      simpa [hc] using hc1
  
    let len4 : ℕ := (n - 3 - (c + 1)) / 2 + 1
    have hend4' : (c + 1) + 2 * len4 - 1 = n - 2 := by
      have hend4 : (c + 1) + 2 * len4 = n - 1 := by
        simpa [len4] using gadget_len4_end_eq_nm1_even n c hnEven hcEven hc1
      omega
  
    have hx1 : 2 * (c / 2 + 1) < n := by
      simpa using seg1_len_bound_lt n c hn5 hc_le
    have hx4 : (c + 1) + 2 * len4 < n := by
      simpa [len4] using seg4_len_bound_lt n c hc1
  
    have hcdiv : 2 * (c / 2) = c := Nat.two_mul_div_two_of_even hcEven
    have hcdiv1 : 2 * (c / 2 + 1) = c + 2 := by
      simpa using two_mul_div_two_add_two_eq_of_even c hcEven
  
    set w1 : Adj3Word n := (List.range' 0 (c / 2 + 1) 2).map (fun j => Fin.ofNat' (n - 2) j)
    set w3 : Adj3Word n := (List.range' 0 (c / 2) 2).map (fun j => Fin.ofNat' (n - 2) j)
    set w4Nat : List ℕ := (List.range' (c + 1) len4 2).flatMap (fun e => [e, e - 1])
    set w4 : Adj3Word n := w4Nat.map (fun j => Fin.ofNat' (n - 2) j)
    set ix : Fin (n - 2) := Fin.ofNat' (n - 2) x
  
    have hword : GadgetGWord n hn5 s = w1 ++ (ix :: (w3 ++ w4)) := by
      simp [GadgetGWord, GadgetGWordNat, hnEven, hc1Nat, hc, hx, len4, w1, w3, w4Nat, w4, ix,
        List.map_append, List.append_assoc]
  
    rw [hword]
    rw [Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := w1) (w2 := ix :: (w3 ++ w4)) (x := (⟨t, ht⟩ : Fin n))]
  
    set j0 : Fin n := (Adj3Eval n hn3 (ix :: (w3 ++ w4))) (⟨t, ht⟩ : Fin n)
    set jf : Fin n := (Adj3Eval n hn3 w1) j0
    change jf.1 = gadgetIdxVal s.1 t
  
    have hw1val : jf.1 = range2ActionVal 0 (c / 2 + 1) j0.1 := by
      have h :=
        Adj3Eval_range2_actionVal (n := n) (hn3 := hn3) (start := 0) (len := c / 2 + 1) (t := j0.1)
          (hx := by simpa [Nat.zero_add] using hx1) (ht := j0.isLt)
      simpa [jf, w1] using h
  
    have happ : (Adj3Eval n hn3 (w3 ++ w4)) (⟨t, ht⟩ : Fin n) = (Adj3Eval n hn3 w3) ((Adj3Eval n hn3 w4) (⟨t, ht⟩ : Fin n)) := by
      simpa using (Adj3Eval_append_apply (n := n) (hn3 := hn3) (w1 := w3) (w2 := w4) (x := (⟨t, ht⟩ : Fin n)))
  
    set j4 : Fin n := (Adj3Eval n hn3 w4) (⟨t, ht⟩ : Fin n)
    set j3 : Fin n := (Adj3Eval n hn3 w3) j4
    have happ' : (Adj3Eval n hn3 (w3 ++ w4)) (⟨t, ht⟩ : Fin n) = j3 := by
      simpa [j3, j4] using happ
  
    have hj4val : j4.1 = flatMapPairsActionVal (c + 1) len4 t := by
      have h :=
        Adj3Eval_flatMap_pairs_actionVal (n := n) (hn5 := hn5) (hn3 := hn3) (start := c + 1) (len := len4) (t := t)
          (hstart := by exact Nat.succ_le_succ (Nat.zero_le c))
          (hx := by simpa using hx4) (ht := ht)
      simpa [j4, w4, w4Nat] using h
  
    have hx3 : 2 * (c / 2) < n := by
      have hle : 2 * (c / 2) ≤ 2 * (c / 2 + 1) := by
        exact Nat.mul_le_mul_left 2 (Nat.le_succ (c / 2))
      exact lt_of_le_of_lt hle hx1
  
    have hj3val : j3.1 = range2ActionVal 0 (c / 2) j4.1 := by
      have h :=
        Adj3Eval_range2_actionVal (n := n) (hn3 := hn3) (start := 0) (len := c / 2) (t := j4.1)
          (hx := by simpa [Nat.zero_add] using hx3) (ht := j4.isLt)
      simpa [j3, w3] using h
  
    have hxk : x < n - 2 := by
      have : s.1 + 1 < n - 2 := by omega
      simpa [hx'] using this
  
    have hixmk : ix = (⟨x, hxk⟩ : Fin (n - 2)) := by
      simpa [ix] using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) x hxk)
  
    have hj0val : (adj3Perm n hn3 ix j3).1 =
        (if j3.1 = x then x + 1 else if j3.1 = x + 1 then x + 2 else if j3.1 = x + 2 then x else j3.1) := by
      have h :=
        adj3Perm_apply_val_nat (n := n) (hn3 := hn3) (k := x) (hk := hxk) (u := j3.1) (hu := j3.isLt)
      simpa [hixmk] using h
  
    have hj0val' : j0.1 =
        (if j3.1 = x then x + 1 else if j3.1 = x + 1 then x + 2 else if j3.1 = x + 2 then x else j3.1) := by
      have hcons := Adj3Eval_cons (n := n) (hn := hn3) (i := ix) (w := w3 ++ w4)
      have hj0 : j0 = adj3Perm n hn3 ix ((Adj3Eval n hn3 (w3 ++ w4)) (⟨t, ht⟩ : Fin n)) := by
        simpa [j0, hcons, Equiv.Perm.mul_apply]
      have hj0' : j0 = adj3Perm n hn3 ix j3 := by
        simpa [happ'] using hj0
      simpa [hj0', hj0val]
  
    have hj4_lt (htc : t < c) : j4.1 = t := by
      have htlt : t < (c + 1) - 1 := by simpa using htc
      have hself := flatMapPairsActionVal_eq_self_of_lt (start := c + 1) (len := len4) (t := t) htlt
      calc
        j4.1 = flatMapPairsActionVal (c + 1) len4 t := hj4val
        _ = t := by simpa using hself
  
    have hj4_ge (htc : c ≤ t) : j4.1 = t + 2 := by
      have hupper : t < (c + 1) + 2 * len4 - 1 := by
        simpa [hend4'] using ht2
      have hmem : (c + 1 - 1 ≤ t) ∧ t < (c + 1) + 2 * len4 - 1 := by
        exact ⟨by simpa using htc, hupper⟩
      have hadd := flatMapPairsActionVal_eq_add2_of_mem (start := c + 1) (len := len4) (t := t) hmem
      calc
        j4.1 = flatMapPairsActionVal (c + 1) len4 t := hj4val
        _ = t + 2 := by simpa using hadd
  
    have hj3_lt (htc : t < c) : j3.1 = t + 1 := by
      have hj4t : j4.1 = t := hj4_lt htc
      have hmem : 0 ≤ t ∧ t < 0 + 2 * (c / 2) := by
        refine ⟨Nat.zero_le t, ?_⟩
        simpa [Nat.zero_add, hcdiv] using htc
      have hadd := range2ActionVal_eq_add1_of_mem 0 (c / 2) t hmem (ne_of_lt hmem.2)
      calc
        j3.1 = range2ActionVal 0 (c / 2) j4.1 := hj3val
        _ = range2ActionVal 0 (c / 2) t := by simpa [hj4t]
        _ = t + 1 := by simpa using hadd
  
    have hj3_ge (htc : c ≤ t) : j3.1 = t + 2 := by
      have hj4t : j4.1 = t + 2 := hj4_ge htc
      have hgt : 0 + 2 * (c / 2) < t + 2 := by
        have : c < t + 2 := by omega
        simpa [Nat.zero_add, hcdiv] using this
      have hself := range2ActionVal_eq_self_of_gt 0 (c / 2) (t + 2) (by simpa [Nat.zero_add] using hgt)
      calc
        j3.1 = range2ActionVal 0 (c / 2) j4.1 := hj3val
        _ = range2ActionVal 0 (c / 2) (t + 2) := by simpa [hj4t]
        _ = t + 2 := by simpa using hself
  
    have hc_cases : c = s.1 ∨ c = s.1 + 1 := by
      by_cases hse : s.1 % 2 = 0
      · exact Or.inl (by simp [hc, hse])
      · exact Or.inr (by simp [hc, hse])
  
    by_cases ht0 : t = s.1
    · by_cases htc : t < c
      · have hxj3 : j3.1 = x := by
          have hj3t : j3.1 = t + 1 := hj3_lt htc
          omega
        have hj0t : j0.1 = t + 2 := by
          have : j0.1 = x + 1 := by simp [hj0val', hxj3]
          omega
        have hmem : 0 ≤ j0.1 ∧ j0.1 < 0 + 2 * (c / 2 + 1) := by
          refine ⟨Nat.zero_le _, ?_⟩
          have : t + 2 < c + 2 := by omega
          simpa [hj0t, Nat.zero_add, hcdiv1] using this
        have hw1 : range2ActionVal 0 (c / 2 + 1) j0.1 = j0.1 + 1 := by
          simpa using range2ActionVal_eq_add1_of_mem 0 (c / 2 + 1) j0.1 hmem (ne_of_lt hmem.2)
        rw [hw1val, hw1]
        simp [gadgetIdxVal, ht0, hj0t]
      · have hge : c ≤ t := le_of_not_gt htc
        have hxj3 : j3.1 = x + 1 := by
          have hj3t : j3.1 = t + 2 := hj3_ge hge
          omega
        have hj0t : j0.1 = t + 3 := by
          have : j0.1 = x + 2 := by simp [hj0val', hxj3]
          omega
        have hgt : 0 + 2 * (c / 2 + 1) < j0.1 := by
          have : c + 2 < t + 3 := by omega
          simpa [hj0t, Nat.zero_add, hcdiv1] using this
        have hw1 : range2ActionVal 0 (c / 2 + 1) j0.1 = j0.1 := by
          simpa using range2ActionVal_eq_self_of_gt 0 (c / 2 + 1) j0.1 (by simpa [Nat.zero_add] using hgt)
        rw [hw1val, hw1]
        simp [gadgetIdxVal, ht0, hj0t]
    · by_cases ht1 : t = s.1 + 1
      · have hx_t : x = t := by omega
        have hge : c ≤ t := by
          cases hc_cases with
          | inl hcs => omega
          | inr hcs1 => omega
        have hxj3 : j3.1 = x + 2 := by
          have hj3t : j3.1 = t + 2 := hj3_ge hge
          omega
        have hj0t : j0.1 = t := by
          have : j0.1 = x := by simp [hj0val', hxj3]
          omega
        have hmem : 0 ≤ j0.1 ∧ j0.1 < 0 + 2 * (c / 2 + 1) := by
          refine ⟨Nat.zero_le _, ?_⟩
          have : t < c + 2 := by omega
          simpa [hj0t, Nat.zero_add, hcdiv1] using this
        have hw1 : range2ActionVal 0 (c / 2 + 1) j0.1 = j0.1 + 1 := by
          simpa using range2ActionVal_eq_add1_of_mem 0 (c / 2 + 1) j0.1 hmem (ne_of_lt hmem.2)
        rw [hw1val, hw1]
        simp [gadgetIdxVal, ht0, ht1, hj0t]
      ·
        have hne0 : t ≠ s.1 := ht0
        have hne1 : t ≠ s.1 + 1 := ht1
        by_cases htc : t < c
        · have hj3t : j3.1 = t + 1 := hj3_lt htc
          have hneqx : j3.1 ≠ x := by
            intro hEq
            have : t = s.1 := by omega
            exact hne0 this
          have hneqx1 : j3.1 ≠ x + 1 := by
            intro hEq
            have : t = s.1 + 1 := by omega
            exact hne1 this
          have hneqx2 : j3.1 ≠ x + 2 := by
            intro hEq
            have ht2s : t = s.1 + 2 := by omega
            have hs_le : c ≤ s.1 + 1 := by
              cases hc_cases with
              | inl hcs => omega
              | inr hcs1 => omega
            have hlt : s.1 + 2 < c := by
              simpa [ht2s] using htc
            have : False := by omega
            exact this.elim
          have hj0t : j0.1 = t + 1 := by
            have : j0.1 = j3.1 := by
              simp [hj0val', hneqx, hneqx1, hneqx2]
            omega
          have hmem : 0 ≤ j0.1 ∧ j0.1 < 0 + 2 * (c / 2 + 1) := by
            refine ⟨Nat.zero_le _, ?_⟩
            have : t + 1 < c + 2 := by omega
            simpa [hj0t, Nat.zero_add, hcdiv1] using this
          have hw1 : range2ActionVal 0 (c / 2 + 1) j0.1 = j0.1 + 1 := by
            simpa using range2ActionVal_eq_add1_of_mem 0 (c / 2 + 1) j0.1 hmem (ne_of_lt hmem.2)
          rw [hw1val, hw1]
          simp [gadgetIdxVal, ht0, ht1, hj0t]
        · have hge : c ≤ t := le_of_not_gt htc
          have hj3t : j3.1 = t + 2 := hj3_ge hge
          have hneqx : j3.1 ≠ x := by
            intro hEq
            have : t = s.1 - 1 := by omega
            have hs_le_c : s.1 ≤ c := by
              cases hc_cases with
              | inl hcs => omega
              | inr hcs1 => omega
            have : t < c := by omega
            exact htc this
          have hneqx1 : j3.1 ≠ x + 1 := by
            intro hEq
            have : t = s.1 := by omega
            exact hne0 this
          have hneqx2 : j3.1 ≠ x + 2 := by
            intro hEq
            have : t = s.1 + 1 := by omega
            exact hne1 this
          have hj0t : j0.1 = t + 2 := by
            have : j0.1 = j3.1 := by
              simp [hj0val', hneqx, hneqx1, hneqx2]
            omega
          have hgt : 0 + 2 * (c / 2 + 1) < j0.1 := by
            have : c + 2 < t + 2 := by omega
            simpa [hj0t, Nat.zero_add, hcdiv1] using this
          have hw1 : range2ActionVal 0 (c / 2 + 1) j0.1 = j0.1 := by
            simpa using range2ActionVal_eq_self_of_gt 0 (c / 2 + 1) j0.1 (by simpa [Nat.zero_add] using hgt)
          rw [hw1val, hw1]
          simp [gadgetIdxVal, ht0, ht1, hj0t]
  
