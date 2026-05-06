import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append_apply
import Cayley4.Adj3Eval_cons
import Cayley4.Adj3Eval_nil
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Perm_ofNat_apply_add2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.range2ActionVal
import Cayley4.range2ActionVal_zero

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

theorem Adj3Eval_range2_actionVal {n : ℕ} [NeZero (n - 2)] (hn3 : 3 ≤ n) (start len t : ℕ)
  (hx : start + 2 * len < n) (ht : t < n) :
  let w : Adj3Word n := (List.range' start len 2).map (fun j => Fin.ofNat' (n - 2) j)
  ((Adj3Eval n hn3 w) (⟨t, ht⟩ : Fin n)).1 = range2ActionVal start len t := by
    classical
    induction len generalizing start t with
    | zero =>
        simp [Adj3Eval_nil, range2ActionVal_zero]
    | succ len ih =>
        have hx2 : start + 2 < n := by
          omega
        have hx_tail : (start + 2) + 2 * len < n := by
          omega
        let wtail : Adj3Word n := (List.range' (start + 2) len 2).map (fun j => Fin.ofNat' (n - 2) j)
        have hyval : ((Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n)).1 = range2ActionVal (start + 2) len t := by
          simpa [wtail] using ih (start := start + 2) (t := t) (hx := hx_tail) (ht := ht)
  
        by_cases hlast : t = start + 2 * Nat.succ len
        ·
          have hrefl : start + 2 * Nat.succ len = (start + 2) + 2 * len := by
            simp [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          have htlast : t = (start + 2) + 2 * len := by
            simpa [hrefl] using hlast
          have htail : range2ActionVal (start + 2) len t = start + 2 := by
            simp [range2ActionVal, htlast]
          have hy : (Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n) = (⟨start + 2, hx2⟩ : Fin n) := by
            apply Fin.ext
            simpa [hyval, htail]
          have hhead :
              adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨start + 2, hx2⟩ : Fin n) =
                (⟨start, lt_of_le_of_lt (Nat.le_add_right start 2) hx2⟩ : Fin n) := by
            simpa using
              (adj3Perm_ofNat_apply_add2 (n := n) (hn3 := hn3) (start := start) (hx := hx2))
          have hlhs :
              ((Adj3Eval n hn3 ((List.range' start (Nat.succ len) 2).map (fun j => Fin.ofNat' (n - 2) j)))
                  (⟨t, ht⟩ : Fin n)).1 = start := by
            simp [wtail, List.range'_succ, Adj3Eval_cons, Equiv.Perm.mul_apply, hy, hhead]
          have hrhs : range2ActionVal start (Nat.succ len) t = start := by
            simp [range2ActionVal, hlast]
          simpa [hrhs] using hlhs
        ·
          by_cases hin : start ≤ t ∧ t < start + 2 * Nat.succ len
          ·
            have hrhs : range2ActionVal start (Nat.succ len) t = t + 1 := by
              simp [range2ActionVal, hlast, hin]
            by_cases ht0 : t = start
            ·
              have htne_tail : t ≠ (start + 2) + 2 * len := by
                have hlt : t < (start + 2) + 2 * len := by
                  rw [ht0]
                  have : start < start + 2 := Nat.lt_add_of_pos_right (by decide : 0 < 2)
                  exact lt_of_lt_of_le this (Nat.le_add_right _ _)
                exact ne_of_lt hlt
              have hnin_tail : ¬((start + 2) ≤ t ∧ t < (start + 2) + 2 * len) := by
                omega
              have htail0 : range2ActionVal (start + 2) len t = t := by
                simp [range2ActionVal, htne_tail, hnin_tail]
              have hy : (Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) := by
                apply Fin.ext
                simpa [hyval, htail0]
              have hstart : start < n := by omega
              have hstart1 : start + 1 < n := by omega
              have htfin : (⟨t, ht⟩ : Fin n) = (⟨start, hstart⟩ : Fin n) := by
                apply Fin.ext
                simpa [ht0]
              have hy' : (Adj3Eval n hn3 wtail) (⟨start, hstart⟩ : Fin n) = (⟨start, hstart⟩ : Fin n) := by
                simpa [htfin] using hy
              have hk : start < n - 2 := by omega
              have hi : (Fin.ofNat' (n - 2) start) = (⟨start, hk⟩ : Fin (n - 2)) := by
                simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) start hk)
              have hpos0 : adj3Pos0 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start, hstart⟩ : Fin n) := by
                apply Fin.ext
                simp [adj3Pos0, hi]
              have hpos1 : adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 1, hstart1⟩ : Fin n) := by
                apply Fin.ext
                simp [adj3Pos1, hi]
              have hhead :
                  adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨start, hstart⟩ : Fin n) =
                    (⟨start + 1, hstart1⟩ : Fin n) := by
                calc
                  adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨start, hstart⟩ : Fin n)
                      = adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (adj3Pos0 n hn3 (Fin.ofNat' (n - 2) start)) := by
                          simpa [hpos0]
                  _ = adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start) :=
                          adj3Perm_apply_pos0 n hn3 (Fin.ofNat' (n - 2) start)
                  _ = (⟨start + 1, hstart1⟩ : Fin n) := by simpa [hpos1]
              have hlhs :
                  ((Adj3Eval n hn3 ((List.range' start (Nat.succ len) 2).map (fun j => Fin.ofNat' (n - 2) j)))
                      (⟨t, ht⟩ : Fin n)).1 = t + 1 := by
                simp [wtail, List.range'_succ, Adj3Eval_cons, Equiv.Perm.mul_apply, htfin, hy', hhead]
                simpa [ht0]
              simpa [hrhs] using hlhs
            ·
              by_cases ht1 : t = start + 1
              ·
                have htne_tail : t ≠ (start + 2) + 2 * len := by
                  have hlt : t < (start + 2) + 2 * len := by
                    rw [ht1]
                    have : start + 1 < start + 2 := by omega
                    exact lt_of_lt_of_le this (Nat.le_add_right _ _)
                  exact ne_of_lt hlt
                have hnin_tail : ¬((start + 2) ≤ t ∧ t < (start + 2) + 2 * len) := by
                  omega
                have htail1 : range2ActionVal (start + 2) len t = t := by
                  simp [range2ActionVal, htne_tail, hnin_tail]
                have hy : (Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) := by
                  apply Fin.ext
                  simpa [hyval, htail1]
                have hstart : start < n := by omega
                have hstart1 : start + 1 < n := by omega
                have htfin : (⟨t, ht⟩ : Fin n) = (⟨start + 1, hstart1⟩ : Fin n) := by
                  apply Fin.ext
                  simpa [ht1]
                have hy' :
                    (Adj3Eval n hn3 wtail) (⟨start + 1, hstart1⟩ : Fin n) = (⟨start + 1, hstart1⟩ : Fin n) := by
                  simpa [htfin] using hy
                have hk : start < n - 2 := by omega
                have hi : (Fin.ofNat' (n - 2) start) = (⟨start, hk⟩ : Fin (n - 2)) := by
                  simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) start hk)
                have hpos1 : adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 1, hstart1⟩ : Fin n) := by
                  apply Fin.ext
                  simp [adj3Pos1, hi]
                have hpos2 : adj3Pos2 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 2, hx2⟩ : Fin n) := by
                  apply Fin.ext
                  simp [adj3Pos2, hi]
                have hhead :
                    adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨start + 1, hstart1⟩ : Fin n) =
                      (⟨start + 2, hx2⟩ : Fin n) := by
                  calc
                    adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨start + 1, hstart1⟩ : Fin n)
                        = adj3Perm n hn3 (Fin.ofNat' (n - 2) start)
                            (adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start)) := by
                              simpa [hpos1]
                    _ = adj3Pos2 n hn3 (Fin.ofNat' (n - 2) start) :=
                          adj3Perm_apply_pos1 n hn3 (Fin.ofNat' (n - 2) start)
                    _ = (⟨start + 2, hx2⟩ : Fin n) := by
                          simpa [hpos2]
                have hlhs :
                    ((Adj3Eval n hn3 ((List.range' start (Nat.succ len) 2).map (fun j => Fin.ofNat' (n - 2) j)))
                        (⟨t, ht⟩ : Fin n)).1 = t + 1 := by
                  simp [wtail, List.range'_succ, Adj3Eval_cons, Equiv.Perm.mul_apply, htfin, hy', hhead]
                  simpa [ht1]
                simpa [hrhs] using hlhs
              ·
                have htwin_tail : (start + 2) ≤ t ∧ t < (start + 2) + 2 * len := by
                  omega
                have htne_tail : t ≠ (start + 2) + 2 * len := ne_of_lt htwin_tail.2
                have htail2 : range2ActionVal (start + 2) len t = t + 1 := by
                  simp [range2ActionVal, htne_tail, htwin_tail]
                have hy1 : ((Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n)).1 = t + 1 := by
                  simpa [hyval, htail2]
                have hyn : t + 1 < n := by omega
                have hyfin : (Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n) = (⟨t + 1, hyn⟩ : Fin n) := by
                  apply Fin.ext
                  simpa [hy1]
                have hstart : start < n := by omega
                have hstart1 : start + 1 < n := by omega
                have hstart2 : start + 2 < n := hx2
                have hne0 : (⟨t + 1, hyn⟩ : Fin n) ≠ (⟨start, hstart⟩ : Fin n) := by
                  intro h
                  have : t + 1 = start := congrArg Fin.val h
                  omega
                have hne1 : (⟨t + 1, hyn⟩ : Fin n) ≠ (⟨start + 1, hstart1⟩ : Fin n) := by
                  intro h
                  have : t + 1 = start + 1 := congrArg Fin.val h
                  omega
                have hne2 : (⟨t + 1, hyn⟩ : Fin n) ≠ (⟨start + 2, hstart2⟩ : Fin n) := by
                  intro h
                  have : t + 1 = start + 2 := congrArg Fin.val h
                  omega
                have hk : start < n - 2 := by omega
                have hi : (Fin.ofNat' (n - 2) start) = (⟨start, hk⟩ : Fin (n - 2)) := by
                  simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) start hk)
                have hpos0 : adj3Pos0 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start, hstart⟩ : Fin n) := by
                  apply Fin.ext
                  simp [adj3Pos0, hi]
                have hpos1 : adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 1, hstart1⟩ : Fin n) := by
                  apply Fin.ext
                  simp [adj3Pos1, hi]
                have hpos2 : adj3Pos2 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 2, hstart2⟩ : Fin n) := by
                  apply Fin.ext
                  simp [adj3Pos2, hi]
                have hfix :
                    adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨t + 1, hyn⟩ : Fin n) =
                      (⟨t + 1, hyn⟩ : Fin n) := by
                  apply adj3Perm_apply_of_ne n hn3 (Fin.ofNat' (n - 2) start) (⟨t + 1, hyn⟩ : Fin n)
                  · intro h; apply hne0; simpa [hpos0] using h
                  · intro h; apply hne1; simpa [hpos1] using h
                  · intro h; apply hne2; simpa [hpos2] using h
                have hlhs :
                    ((Adj3Eval n hn3 ((List.range' start (Nat.succ len) 2).map (fun j => Fin.ofNat' (n - 2) j)))
                        (⟨t, ht⟩ : Fin n)).1 = t + 1 := by
                  simp [wtail, List.range'_succ, Adj3Eval_cons, Equiv.Perm.mul_apply, hyfin, hfix]
                simpa [hrhs] using hlhs
          ·
            have hrhs : range2ActionVal start (Nat.succ len) t = t := by
              simp [range2ActionVal, hlast, hin]
            have htne_tail : t ≠ (start + 2) + 2 * len := by
              have hrefl : (start + 2) + 2 * len = start + 2 * Nat.succ len := by
                simp [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
              intro h
              apply hlast
              simpa [hrefl] using h
            have hnin_tail : ¬((start + 2) ≤ t ∧ t < (start + 2) + 2 * len) := by
              omega
            have htail : range2ActionVal (start + 2) len t = t := by
              simp [range2ActionVal, htne_tail, hnin_tail]
            have hy : (Adj3Eval n hn3 wtail) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) := by
              apply Fin.ext
              simpa [hyval, htail]
            have hstart : start < n := by omega
            have hstart1 : start + 1 < n := by omega
            have hstart2 : start + 2 < n := by omega
            have hne0 : (⟨t, ht⟩ : Fin n) ≠ (⟨start, hstart⟩ : Fin n) := by
              intro h
              have : t = start := congrArg Fin.val h
              omega
            have hne1 : (⟨t, ht⟩ : Fin n) ≠ (⟨start + 1, hstart1⟩ : Fin n) := by
              intro h
              have : t = start + 1 := congrArg Fin.val h
              omega
            have hne2 : (⟨t, ht⟩ : Fin n) ≠ (⟨start + 2, hstart2⟩ : Fin n) := by
              intro h
              have : t = start + 2 := congrArg Fin.val h
              omega
            have hk : start < n - 2 := by omega
            have hi : (Fin.ofNat' (n - 2) start) = (⟨start, hk⟩ : Fin (n - 2)) := by
              simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) start hk)
            have hpos0 : adj3Pos0 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start, hstart⟩ : Fin n) := by
              apply Fin.ext
              simp [adj3Pos0, hi]
            have hpos1 : adj3Pos1 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 1, hstart1⟩ : Fin n) := by
              apply Fin.ext
              simp [adj3Pos1, hi]
            have hpos2 : adj3Pos2 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 2, hstart2⟩ : Fin n) := by
              apply Fin.ext
              simp [adj3Pos2, hi]
            have hfix :
                adj3Perm n hn3 (Fin.ofNat' (n - 2) start) (⟨t, ht⟩ : Fin n) = (⟨t, ht⟩ : Fin n) := by
              apply adj3Perm_apply_of_ne n hn3 (Fin.ofNat' (n - 2) start) (⟨t, ht⟩ : Fin n)
              · intro h; apply hne0; simpa [hpos0] using h
              · intro h; apply hne1; simpa [hpos1] using h
              · intro h; apply hne2; simpa [hpos2] using h
            have hlhs :
                ((Adj3Eval n hn3 ((List.range' start (Nat.succ len) 2).map (fun j => Fin.ofNat' (n - 2) j)))
                    (⟨t, ht⟩ : Fin n)).1 = t := by
              simp [wtail, List.range'_succ, Adj3Eval_cons, Equiv.Perm.mul_apply, hy, hfix]
            simpa [hrhs] using hlhs
  
