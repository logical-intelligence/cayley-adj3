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
import Cayley4.gadget_c_odd_le
import Cayley4.gadget_c_odd_odd
import Cayley4.gadget_len1_eq_c
import Cayley4.gadget_len2_end_eq_nm1_odd
import Cayley4.gadget_x_odd_eq
import Cayley4.range'_one
import Cayley4.range2ActionVal
import Cayley4.range2ActionVal_eq_add1_of_mem
import Cayley4.range2ActionVal_eq_self_of_gt
import Cayley4.range2ActionVal_eq_self_of_lt
import Cayley4.range2ActionVal_eq_self_of_lt_or_gt
import Cayley4.seg1_odd_len_bound_lt
import Cayley4.seg4_len_bound_lt
import Cayley4.sub4_add_one
import Cayley4.sub4_add_one_le_sub3_of_le
import Cayley4.sub_one_add_one_eq_of_pos
import Cayley4.two_mul_div_two_add_two_le
import Cayley4.two_mul_div_two_le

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

theorem GadgetGWord_action_lt_odd (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) (hnOdd : n % 2 = 1) (hn3 : 3 ≤ n)
  (j : Fin n) (hj : j.1 < n - 2) :
  ((Adj3Eval n hn3 (GadgetGWord n hn5 s)) j).1 = gadgetIdxVal s.1 j.1 := by
    classical
    rcases j with ⟨t, ht⟩
    have ht2 : t < n - 2 := by simpa using hj
    change ((Adj3Eval n hn3 (GadgetGWord n hn5 s)) (⟨t, ht⟩ : Fin n)).1 = gadgetIdxVal s.1 t
  
    have hn4 : 4 ≤ n := by omega
    letI : NeZero (n - 2) := ⟨by omega⟩
  
    have hneven : ¬ n % 2 = 0 := by omega
  
    set c : ℕ := if s.1 % 2 = 0 then s.1 + 1 else s.1 with hc
    set x : ℕ := if s.1 % 2 = 0 then c else c + 1 with hxdef
    have hx : x = s.1 + 1 := by
      simpa [c, x] using (gadget_x_odd_eq (s := s.1))
  
    have hcOdd : Odd c := by
      simpa [c] using gadget_c_odd_odd n hn5 hnOdd s
    have hc_le : c ≤ n - 4 := by
      simpa [c] using gadget_c_odd_le n hn5 hnOdd s
    have hcpos : 1 ≤ c := by
      rcases hcOdd with ⟨k, hk⟩
      have : 1 ≤ 2 * k + 1 := by omega
      simpa [hk] using this
    have hc1 : c + 1 ≤ n - 3 := sub4_add_one_le_sub3_of_le n hn4 c hc_le
  
    let len1 : ℕ := (c - 1) / 2
    have hlen1_end : 1 + 2 * len1 = c := by
      simpa [len1] using gadget_len1_eq_c c hcOdd
    have hx1 : 1 + 2 * len1 < n := by
      simpa [len1] using seg1_odd_len_bound_lt n c hn5 hc_le hcpos
  
    let len2 : ℕ := (n - 3 - (c + 1)) / 2 + 1
    have hlen2_end : (c + 1) + 2 * len2 = n - 1 := by
      simpa [len2] using gadget_len2_end_eq_nm1_odd n c hnOdd hcOdd hc1
    have hx2 : (c + 1) + 2 * len2 < n := by
      simpa [len2] using seg4_len_bound_lt n c hc1
  
    set seg1Nat : List ℕ := (List.range' 1 len1 2).flatMap (fun k => [k, k - 1]) with hseg1
    set seg5Nat : List ℕ := (List.range' (c + 1) len2 2).flatMap (fun e => [e, e - 1]) with hseg5
    set w1 : Adj3Word n := seg1Nat.map (fun j => Fin.ofNat' (n - 2) j) with hw1
    set w5 : Adj3Word n := seg5Nat.map (fun j => Fin.ofNat' (n - 2) j) with hw5
    set wmid : Adj3Word n :=
        [Fin.ofNat' (n - 2) c, Fin.ofNat' (n - 2) x, Fin.ofNat' (n - 2) (c - 1)] with hwmid
  
    have hword : GadgetGWord n hn5 s = w1 ++ (wmid ++ w5) := by
      simp [GadgetGWord, GadgetGWordNat, hneven, c, x, hc1, len1, len2,
        seg1Nat, seg5Nat, w1, w5, wmid, List.map_append, List.append_assoc]
  
    rw [hword]
  
    let cycle (k u : ℕ) : ℕ :=
      if u = k then k + 1 else if u = k + 1 then k + 2 else if u = k + 2 then k else u
  
    have hperm_val_ofNat (k : ℕ) (hk : k < n - 2) (y : Fin n) :
        (adj3Perm n hn3 (Fin.ofNat' (n - 2) k) y).1 = cycle k y.1 := by
      have hi : (Fin.ofNat' (n - 2) k) = (⟨k, hk⟩ : Fin (n - 2)) := by
        simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) k hk)
      simpa [cycle, hi] using (adj3Perm_apply_val_nat n hn3 k hk y.1 y.isLt)
  
    let j0 : Fin n := ⟨t, ht⟩
    let j5 : Fin n := (Adj3Eval n hn3 w5) j0
  
    have hj5_val : j5.1 = flatMapPairsActionVal (c + 1) len2 t := by
      have h :=
        (Adj3Eval_flatMap_pairs_actionVal (n := n) (hn5 := hn5) (hn3 := hn3)
          (start := c + 1) (len := len2) (t := t)
          (hstart := by omega) (hx := hx2) (ht := ht))
      simpa [j5, w5, seg5Nat] using h
  
    have hj5_simp : j5.1 = (if c ≤ t then t + 2 else t) := by
      by_cases hct : c ≤ t
      · have hmem : (c + 1) - 1 ≤ t ∧ t < (c + 1) + 2 * len2 - 1 := by
          constructor
          · omega
          · omega
        have hact : flatMapPairsActionVal (c + 1) len2 t = t + 2 := by
          simpa using
            (flatMapPairsActionVal_eq_add2_of_mem (start := c + 1) (len := len2) (t := t) hmem)
        rw [hj5_val, hact]
        simp [hct]
      · have hact : flatMapPairsActionVal (c + 1) len2 t = t := by
          have : t < (c + 1) - 1 := by omega
          simpa using
            (flatMapPairsActionVal_eq_self_of_lt (start := c + 1) (len := len2) (t := t) this)
        rw [hj5_val, hact]
        simp [hct]
  
    have hwmid_eval :
        Adj3Eval n hn3 wmid =
          adj3Perm n hn3 (Fin.ofNat' (n - 2) c) *
            (adj3Perm n hn3 (Fin.ofNat' (n - 2) x) *
              adj3Perm n hn3 (Fin.ofNat' (n - 2) (c - 1))) := by
      have hcons :=
        (Adj3Eval_cons (n := n) (hn := hn3)
          (i := Fin.ofNat' (n - 2) c)
          (w := [Fin.ofNat' (n - 2) x, Fin.ofNat' (n - 2) (c - 1)]))
      have hcons' :
          Adj3Eval n hn3 wmid =
            adj3Perm n hn3 (Fin.ofNat' (n - 2) c) *
              Adj3Eval n hn3 [Fin.ofNat' (n - 2) x, Fin.ofNat' (n - 2) (c - 1)] := by
        simpa [wmid] using hcons
      have hpair :=
        (Adj3Eval_pair (n := n) (hn := hn3)
          (i := Fin.ofNat' (n - 2) x)
          (j := Fin.ofNat' (n - 2) (c - 1)))
      have h2 :
          adj3Perm n hn3 (Fin.ofNat' (n - 2) c) *
              Adj3Eval n hn3 [Fin.ofNat' (n - 2) x, Fin.ofNat' (n - 2) (c - 1)] =
            adj3Perm n hn3 (Fin.ofNat' (n - 2) c) *
              (adj3Perm n hn3 (Fin.ofNat' (n - 2) x) *
                adj3Perm n hn3 (Fin.ofNat' (n - 2) (c - 1))) := by
        simpa using congrArg (fun E => adj3Perm n hn3 (Fin.ofNat' (n - 2) c) * E) hpair
      exact hcons'.trans h2
  
    have hA :
        (Adj3Eval n hn3 (w1 ++ (wmid ++ w5)) j0).1 =
          ((Adj3Eval n hn3 w1) ((Adj3Eval n hn3 (wmid ++ w5)) j0)).1 := by
      have := Adj3Eval_append_apply n hn3 w1 (wmid ++ w5) j0
      simpa using congrArg Fin.val this
  
    have hB : (Adj3Eval n hn3 (wmid ++ w5) j0) = (Adj3Eval n hn3 wmid) j5 := by
      simpa [j5] using (Adj3Eval_append_apply n hn3 wmid w5 j0)
  
    let jmid : Fin n := (Adj3Eval n hn3 wmid) j5
  
    have hrew : (Adj3Eval n hn3 (w1 ++ (wmid ++ w5)) j0).1 = ((Adj3Eval n hn3 w1) jmid).1 := by
      simpa [jmid, hB] using hA
  
    have hw1_val : ((Adj3Eval n hn3 w1) jmid).1 = flatMapPairsActionVal 1 len1 jmid.1 := by
      have h :=
        (Adj3Eval_flatMap_pairs_actionVal (n := n) (hn5 := hn5) (hn3 := hn3)
          (start := 1) (len := len1) (t := jmid.1)
          (hstart := by decide) (hx := hx1) (ht := jmid.isLt))
      simpa [w1, seg1Nat] using h
  
    rw [hrew, hw1_val]
  
    have hc_lt : c < n - 2 := by omega
    have hx_lt : x < n - 2 := by omega
    have hcm1_lt : c - 1 < n - 2 := by omega
  
    let u : ℕ := if c ≤ t then t + 2 else t
  
    let y1 : ℕ := cycle (c - 1) u
    let y2 : ℕ := cycle x y1
    let y3 : ℕ := cycle c y2
  
    have hjmid_val' : jmid.1 = y3 := by
      let y1f : Fin n := adj3Perm n hn3 (Fin.ofNat' (n - 2) (c - 1)) j5
      let y2f : Fin n := adj3Perm n hn3 (Fin.ofNat' (n - 2) x) y1f
      let y3f : Fin n := adj3Perm n hn3 (Fin.ofNat' (n - 2) c) y2f
      have hjmid_eq : jmid = y3f := by
        have h := congrArg (fun f => f j5) hwmid_eval
        simpa [jmid, y3f, y2f, y1f, mul_assoc] using h
      have hy1f : y1f.1 = y1 := by
        have : y1f.1 = cycle (c - 1) j5.1 := by
          simpa [y1f] using hperm_val_ofNat (k := c - 1) hcm1_lt j5
        simpa [y1, u, hj5_simp] using this
      have hy2f : y2f.1 = y2 := by
        have : y2f.1 = cycle x y1f.1 := by
          simpa [y2f] using hperm_val_ofNat (k := x) hx_lt y1f
        simpa [y2, hy1f] using this
      have hy3f : y3f.1 = y3 := by
        have : y3f.1 = cycle c y2f.1 := by
          simpa [y3f] using hperm_val_ofNat (k := c) hc_lt y2f
        simpa [y3, hy2f] using this
      calc
        jmid.1 = y3f.1 := by simpa [hjmid_eq]
        _ = y3 := hy3f
  
    rw [hjmid_val']
  
    -- now split on the parity of s.1 (this decides c and x)
    by_cases hsEven : s.1 % 2 = 0
    · -- even s.1
      have hcEq : c = s.1 + 1 := by simp [c, hsEven]
      have hxEq : x = c := by simpa [hcEq] using hx
      have hcm1Eq : c - 1 = s.1 := by omega
  
      by_cases ht0 : t = s.1
      · subst ht0
        have hct : ¬ c ≤ s.1 := by
          have : ¬ (s.1 + 1 ≤ s.1) := by omega
          simpa [hcEq] using this
        have hu' : u = s.1 := by simp [u, hct]
        have hy1' : y1 = s.1 + 1 := by
          simp [y1, cycle, hu', hcm1Eq]
        have hy2' : y2 = s.1 + 2 := by
          simp [y2, cycle, hy1', hcEq, hxEq]
        have hy3' : y3 = s.1 + 3 := by
          simp [y3, cycle, hy2', hcEq, hxEq]
        have hgt' : 1 + 2 * len1 < s.1 + 3 := by
          have : c < s.1 + 3 := by
            simpa [hcEq] using (by omega : s.1 + 1 < s.1 + 3)
          simpa [hlen1_end] using this
        have hact : flatMapPairsActionVal 1 len1 (s.1 + 3) = s.1 + 3 := by
          simpa using
            (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := s.1 + 3) hgt')
        rw [hy3', hact]
        simp [gadgetIdxVal]
  
      · by_cases ht1 : t = s.1 + 1
        · subst ht1
          have hct : c ≤ s.1 + 1 := by simpa [hcEq]
          have hu' : u = s.1 + 3 := by
            have hu0 : u = (s.1 + 1) + 2 := by simp [u, hct]
            calc
              u = (s.1 + 1) + 2 := hu0
              _ = s.1 + 3 := by omega
          have hne0 : u ≠ s.1 := by
            rw [hu']
            omega
          have hne1 : u ≠ s.1 + 1 := by
            rw [hu']
            omega
          have hne2 : u ≠ s.1 + 2 := by
            rw [hu']
            omega
          have hy1' : y1 = s.1 + 3 := by
            simp [y1, cycle, hu', hcm1Eq, hne0, hne1, hne2]
          have hy2' : y2 = s.1 + 1 := by
            simp [y2, cycle, hy1', hcEq, hxEq]
          have hy3' : y3 = s.1 + 2 := by
            simp [y3, cycle, hy2', hcEq, hxEq]
          have hgt' : 1 + 2 * len1 < s.1 + 2 := by
            have : c < s.1 + 2 := by
              simpa [hcEq] using (by omega : s.1 + 1 < s.1 + 2)
            simpa [hlen1_end] using this
          have hact : flatMapPairsActionVal 1 len1 (s.1 + 2) = s.1 + 2 := by
            simpa using
              (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := s.1 + 2) hgt')
          rw [hy3', hact]
          simp [gadgetIdxVal]
  
        · have ht_ne_s : t ≠ s.1 := ht0
          have ht_ne_s1 : t ≠ s.1 + 1 := ht1
          by_cases hlt : t < s.1
          · have hct : ¬ c ≤ t := by
              have : ¬ (s.1 + 1 ≤ t) := by omega
              simpa [hcEq] using this
            have hu' : u = t := by simp [u, hct]
            have ht_ne_s2 : t ≠ s.1 + 2 := by omega
            have hy1' : y1 = t := by
              simp [y1, cycle, hu', hcm1Eq, ht_ne_s, ht_ne_s1, ht_ne_s2]
            have ht_ne_s3 : t ≠ s.1 + 3 := by omega
            have hy2' : y2 = t := by
              simp [y2, cycle, hy1', hcEq, hxEq, ht_ne_s1, ht_ne_s2, ht_ne_s3]
            have hy3' : y3 = t := by
              simp [y3, cycle, hy2', hcEq, hxEq, ht_ne_s1, ht_ne_s2, ht_ne_s3]
            have hmem : (1 - 1 ≤ t) ∧ t < 1 + 2 * len1 - 1 := by
              constructor
              · exact Nat.zero_le t
              · have : t < c - 1 := by
                  have : t < s.1 := hlt
                  omega
                simpa [hlen1_end] using this
            have hact : flatMapPairsActionVal 1 len1 t = t + 2 := by
              simpa using
                (flatMapPairsActionVal_eq_add2_of_mem (start := 1) (len := len1) (t := t) hmem)
            rw [hy3', hact]
            simp [gadgetIdxVal, ht_ne_s, ht_ne_s1]
          · have hct : c ≤ t := by
              have : s.1 + 1 ≤ t := by omega
              simpa [hcEq] using this
            have hu' : u = t + 2 := by simp [u, hct]
            have hne0 : t + 2 ≠ s.1 := by omega
            have hne1 : t + 2 ≠ s.1 + 1 := by omega
            have hne2 : t + 2 ≠ s.1 + 2 := by omega
            have hy1' : y1 = t + 2 := by
              simp [y1, cycle, hu', hcm1Eq, ht_ne_s, ht_ne_s1, hne0, hne1, hne2]
            have hne3 : t + 2 ≠ s.1 + 3 := by omega
            have hy2' : y2 = t + 2 := by
              simp [y2, cycle, hy1', hcEq, hxEq, ht_ne_s, ht_ne_s1, hne1, hne2, hne3]
            have hy3' : y3 = t + 2 := by
              simp [y3, cycle, hy2', hcEq, hxEq, ht_ne_s, ht_ne_s1, hne1, hne2, hne3]
            have hgt' : 1 + 2 * len1 < t + 2 := by
              have : c < t + 2 := by
                have : s.1 + 1 < t + 2 := by omega
                simpa [hcEq] using this
              simpa [hlen1_end] using this
            have hact : flatMapPairsActionVal 1 len1 (t + 2) = t + 2 := by
              simpa using
                (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := t + 2) hgt')
            rw [hy3', hact]
            simp [gadgetIdxVal, ht_ne_s, ht_ne_s1]
  
    · -- odd s.1
      have hcEq : c = s.1 := by simp [c, hsEven]
      have hxEq' : x = c + 1 := by simp [x, hsEven]
  
      -- s.1 is positive since s.1 % 2 ≠ 0
      have hspos : 0 < s.1 := by
        have hsne0 : s.1 ≠ 0 := by
          intro hs0
          have : s.1 % 2 = 0 := by simp [hs0]
          exact hsEven this
        exact Nat.pos_of_ne_zero hsne0
  
      by_cases ht0 : t = s.1
      · subst ht0
        have hct : c ≤ s.1 := by simpa [hcEq]
        have hu' : u = s.1 + 2 := by
          simp [u, hct]
        have h0 : s.1 + 2 ≠ s.1 - 1 := by omega
        have h1 : s.1 + 1 ≠ s.1 - 1 := by omega
        have h2 : s.1 ≠ s.1 - 1 := by omega
        have hy1' : y1 = s.1 + 2 := by
          simp [y1, cycle, hu', hcEq, h0, h1, h2]
        have hy2' : y2 = s.1 + 3 := by
          simp [y2, cycle, hy1', hxEq', hcEq]
        have hne0' : y2 ≠ s.1 := by
          rw [hy2']
          omega
        have hne1' : y2 ≠ s.1 + 1 := by
          rw [hy2']
          omega
        have hne2' : y2 ≠ s.1 + 2 := by
          rw [hy2']
          omega
        have hy3' : y3 = s.1 + 3 := by
          simp [y3, cycle, hy2', hcEq, hne0', hne1', hne2']
        have hgt' : 1 + 2 * len1 < s.1 + 3 := by
          have : c < s.1 + 3 := by
            simpa [hcEq] using (by omega : s.1 < s.1 + 3)
          simpa [hlen1_end] using this
        have hact : flatMapPairsActionVal 1 len1 (s.1 + 3) = s.1 + 3 := by
          simpa using
            (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := s.1 + 3) hgt')
        rw [hy3', hact]
        simp [gadgetIdxVal]
  
      · by_cases ht1 : t = s.1 + 1
        · subst ht1
          have hct : c ≤ s.1 + 1 := by
            have : s.1 ≤ s.1 + 1 := Nat.le_succ _
            simpa [hcEq] using this
          have hu' : u = s.1 + 3 := by
            have hu0 : u = (s.1 + 1) + 2 := by simp [u, hct]
            calc
              u = (s.1 + 1) + 2 := hu0
              _ = s.1 + 3 := by omega
          have h0 : s.1 + 3 ≠ s.1 - 1 := by omega
          have h1 : s.1 + 2 ≠ s.1 - 1 := by omega
          have h2 : s.1 + 1 ≠ s.1 - 1 := by omega
          have hy1' : y1 = s.1 + 3 := by
            simp [y1, cycle, hu', hcEq, h0, h1, h2]
          have hy2' : y2 = s.1 + 1 := by
            simp [y2, cycle, hy1', hxEq', hcEq]
          have hy3' : y3 = s.1 + 2 := by
            simp [y3, cycle, hy2', hcEq]
          have hgt' : 1 + 2 * len1 < s.1 + 2 := by
            have : c < s.1 + 2 := by
              simpa [hcEq] using (by omega : s.1 < s.1 + 2)
            simpa [hlen1_end] using this
          have hact : flatMapPairsActionVal 1 len1 (s.1 + 2) = s.1 + 2 := by
            simpa using
              (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := s.1 + 2) hgt')
          rw [hy3', hact]
          simp [gadgetIdxVal]
  
        · have ht_ne_s : t ≠ s.1 := ht0
          have ht_ne_s1 : t ≠ s.1 + 1 := ht1
          by_cases hlt : t < s.1
          · by_cases htsm1 : t = s.1 - 1
            · have hct : ¬ c ≤ t := by
                have : ¬ (s.1 ≤ t) := by omega
                simpa [hcEq] using this
              have hu' : u = t := by simp [u, hct]
              have hsub : s.1 - 1 + 1 = s.1 := sub_one_add_one_eq_of_pos s.1 hspos
              have hy1' : y1 = s.1 := by
                simp [y1, cycle, hu', hcEq, htsm1, hsub]
              have hne0' : s.1 ≠ s.1 + 1 := by omega
              have hne1' : s.1 ≠ s.1 + 2 := by omega
              have hne2' : s.1 ≠ s.1 + 3 := by omega
              have hy2' : y2 = s.1 := by
                simp [y2, cycle, hy1', hxEq', hcEq, hne0', hne1', hne2']
              have hy3' : y3 = s.1 + 1 := by
                simp [y3, cycle, hy2', hcEq]
              have hgt' : 1 + 2 * len1 < t + 2 := by
                subst htsm1
                have : c < (s.1 - 1) + 2 := by
                  simpa [hcEq] using (by omega : s.1 < (s.1 - 1) + 2)
                simpa [hlen1_end] using this
              have hact : flatMapPairsActionVal 1 len1 (t + 2) = t + 2 := by
                simpa using
                  (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := t + 2) hgt')
              have : y3 = t + 2 := by
                subst htsm1
                simpa [hy3'] using (by omega : s.1 + 1 = (s.1 - 1) + 2)
              rw [this, hact]
              simp [gadgetIdxVal, ht_ne_s, ht_ne_s1]
  
            · have hct : ¬ c ≤ t := by
                have : ¬ (s.1 ≤ t) := by omega
                simpa [hcEq] using this
              have hu' : u = t := by simp [u, hct]
              have htlt' : t < s.1 - 1 := by omega
              have ht_ne_sm1 : t ≠ s.1 - 1 := htsm1
              have hsub1 : s.1 - 1 + 1 = s.1 := sub_one_add_one_eq_of_pos s.1 hspos
              have hsub2 : s.1 - 1 + 2 = s.1 + 1 := by omega
              have ht_ne_k1 : t ≠ s.1 - 1 + 1 := by
                simpa [hsub1] using ht_ne_s
              have ht_ne_k2 : t ≠ s.1 - 1 + 2 := by
                simpa [hsub2] using (by omega : t ≠ s.1 + 1)
              have hy1' : y1 = t := by
                simp [y1, cycle, hu', hcEq, ht_ne_sm1, ht_ne_k1, ht_ne_k2]
              have hne1'' : t ≠ s.1 + 2 := by omega
              have hne2'' : t ≠ s.1 + 3 := by omega
              have hy2' : y2 = t := by
                simp [y2, cycle, hy1', hxEq', hcEq, ht_ne_s1, hne1'', hne2'']
              have hy3' : y3 = t := by
                have hne0 : t ≠ s.1 := ht_ne_s
                have hne1 : t ≠ s.1 + 1 := ht_ne_s1
                have hne2 : t ≠ s.1 + 2 := by omega
                simp [y3, cycle, hy2', hcEq, hne0, hne1, hne2]
              have hmem : (1 - 1 ≤ t) ∧ t < 1 + 2 * len1 - 1 := by
                constructor
                · exact Nat.zero_le t
                · have : t < c - 1 := by
                    have : t < s.1 - 1 := htlt'
                    omega
                  simpa [hlen1_end] using this
              have hact : flatMapPairsActionVal 1 len1 t = t + 2 := by
                simpa using
                  (flatMapPairsActionVal_eq_add2_of_mem (start := 1) (len := len1) (t := t) hmem)
              rw [hy3', hact]
              simp [gadgetIdxVal, ht_ne_s, ht_ne_s1]
  
          · have hct : c ≤ t := by
              have : s.1 ≤ t := by omega
              simpa [hcEq] using this
            have hu' : u = t + 2 := by simp [u, hct]
            have ht_ge_s : s.1 ≤ t := by omega
            have ht_ne_sm1 : t ≠ s.1 - 1 := by omega
            have ht1_ne_sm1 : t + 1 ≠ s.1 - 1 := by omega
            have hy1' : y1 = t + 2 := by
              have hne0 : t + 2 ≠ s.1 - 1 := by omega
              have hne1 : t + 1 ≠ s.1 - 1 := by omega
              have hne2 : t ≠ s.1 - 1 := by omega
              simp [y1, cycle, hu', hcEq, hne0, hne1, hne2]
            have hy2' : y2 = t + 2 := by
              have hA : t + 2 ≠ s.1 + 1 := by omega
              have hB : t + 2 ≠ s.1 + 2 := by
                intro hEq
                have : t = s.1 := by omega
                exact ht_ne_s this
              have hC : t + 2 ≠ s.1 + 3 := by
                intro hEq
                have : t = s.1 + 1 := by omega
                exact ht_ne_s1 this
              simp [y2, cycle, hy1', hx, ht_ne_s, ht_ne_s1, hA, hB, hC]
            have hy3' : y3 = t + 2 := by
              have hA : t + 2 ≠ s.1 := by omega
              have hB : t + 2 ≠ s.1 + 1 := by omega
              have hC : t + 2 ≠ s.1 + 2 := by
                intro hEq
                have : t = s.1 := by omega
                exact ht_ne_s this
              simp [y3, cycle, hy2', hcEq, ht_ne_s, hA, hB, hC]
            have hgt' : 1 + 2 * len1 < t + 2 := by
              have : c < t + 2 := by
                have : s.1 < t + 2 := by omega
                simpa [hcEq] using this
              simpa [hlen1_end] using this
            have hact : flatMapPairsActionVal 1 len1 (t + 2) = t + 2 := by
              simpa using
                (flatMapPairsActionVal_eq_self_of_gt (start := 1) (len := len1) (t := t + 2) hgt')
            rw [hy3', hact]
            simp [gadgetIdxVal, ht_ne_s, ht_ne_s1]
  
