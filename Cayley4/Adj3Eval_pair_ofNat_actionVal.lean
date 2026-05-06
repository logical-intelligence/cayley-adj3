import Mathlib
import Cayley4.Basic
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_pair
import Cayley4.Adj3Eval_pair_ofNat_eq_swaps
import Cayley4.Adj3Eval_pair_ofNat_fix_of_lt_or_gt
import Cayley4.Adj3Word
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Perm
import Cayley4.adj3Perm_gadget4_rev_ofNat
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.pairActionVal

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

theorem Adj3Eval_pair_ofNat_actionVal {n : ℕ} [NeZero (n - 2)] (hn5 : 5 ≤ n) (hn3 : 3 ≤ n)
  (start t : ℕ) (hstart : 1 ≤ start) (hx : start + 2 < n) (ht : t < n) :
  let i0 : Fin (n - 2) := Fin.ofNat' (n - 2) (start - 1)
  let i1 : Fin (n - 2) := Fin.ofNat' (n - 2) start
  ((Adj3Eval n hn3 [i1, i0]) (⟨t, ht⟩ : Fin n)).1 = pairActionVal start t := by
    classical
    -- unfold the `let`-binders `i0`, `i1` in the goal
    simp
  
    -- basic bounds needed to identify the special points
    have hstart_lt_n : start < n :=
      lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hx
    have hstartm1_lt_n : start - 1 < n :=
      lt_of_le_of_lt (Nat.sub_le start 1) hstart_lt_n
    have hstartp1_lt_n : start + 1 < n :=
      lt_trans (Nat.lt_succ_self (start + 1)) hx
  
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 3) hn3
    have hstart_lt_n2 : start < n - 2 := by
      have h : start + 2 < (n - 2) + 2 := by
        simpa [Nat.sub_add_cancel hn2] using hx
      exact (Nat.add_lt_add_iff_right).1 h
    have hstartm1_lt_n2 : start - 1 < n - 2 := by
      have hlt : start - 1 < start := by
        omega
      exact lt_trans hlt hstart_lt_n2
  
    have hi0 : (Fin.ofNat' (n - 2) (start - 1)) = (⟨start - 1, hstartm1_lt_n2⟩ : Fin (n - 2)) := by
      simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start - 1) hstartm1_lt_n2)
    have hi1 : (Fin.ofNat' (n - 2) start) = (⟨start, hstart_lt_n2⟩ : Fin (n - 2)) := by
      simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) (k := start) hstart_lt_n2)
  
    have hstartm1_add2 : start - 1 + 2 = start + 1 := by
      omega
  
    have hp0 : adj3Pos0 n hn3 (Fin.ofNat' (n - 2) (start - 1)) = (⟨start - 1, hstartm1_lt_n⟩ : Fin n) := by
      ext
      simp [adj3Pos0, hi0]
    have hp1 : adj3Pos1 n hn3 (Fin.ofNat' (n - 2) (start - 1)) = (⟨start, hstart_lt_n⟩ : Fin n) := by
      ext
      simp [adj3Pos1, hi0, Nat.sub_add_cancel hstart]
    have hp2 : adj3Pos2 n hn3 (Fin.ofNat' (n - 2) (start - 1)) = (⟨start + 1, hstartp1_lt_n⟩ : Fin n) := by
      ext
      simp [adj3Pos2, hi0, hstartm1_add2]
    have hp3 : adj3Pos2 n hn3 (Fin.ofNat' (n - 2) start) = (⟨start + 2, hx⟩ : Fin n) := by
      ext
      simp [adj3Pos2, hi1]
  
    have hperm0 :=
      (adj3Perm_gadget4_rev_ofNat (n := n) (hn5 := hn5) (hn3 := hn3)
        (start := start) (hstart := hstart) (hx := hx))
  
    have hperm :
        Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)]
          =
            Equiv.swap (⟨start - 1, hstartm1_lt_n⟩ : Fin n) (⟨start + 1, hstartp1_lt_n⟩ : Fin n)
              *
            Equiv.swap (⟨start, hstart_lt_n⟩ : Fin n) (⟨start + 2, hx⟩ : Fin n) := by
      simpa [hp0, hp1, hp2, hp3] using hperm0
  
    -- now split on the four special values of `t`
    by_cases h2 : t = start + 2
    · subst t
      have hxFin : (⟨start + 2, ht⟩ : Fin n) = (⟨start + 2, hx⟩ : Fin n) := by
        ext
        rfl
      have hne10Nat : start ≠ start - 1 := by omega
      have hne12Nat : start ≠ start + 1 := by omega
      have hne10 : (⟨start, hstart_lt_n⟩ : Fin n) ≠ (⟨start - 1, hstartm1_lt_n⟩ : Fin n) := by
        intro h
        apply hne10Nat
        simpa using congrArg Fin.val h
      have hne12 : (⟨start, hstart_lt_n⟩ : Fin n) ≠ (⟨start + 1, hstartp1_lt_n⟩ : Fin n) := by
        intro h
        apply hne12Nat
        simpa using congrArg Fin.val h
  
      have hfin :
          (Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
              (⟨start + 2, ht⟩ : Fin n)
            = (⟨start, hstart_lt_n⟩ : Fin n) := by
        rw [hperm]
        simp [Equiv.Perm.mul_apply, hxFin, Equiv.swap_apply_of_ne_of_ne hne10 hne12]
  
      have hval :
          ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                (⟨start + 2, ht⟩ : Fin n)).1 = start := by
        simpa using congrArg Fin.val hfin
      simpa [pairActionVal] using hval
  
    · by_cases h1 : t = start + 1
      · subst t
        have hxFin : (⟨start + 1, ht⟩ : Fin n) = (⟨start + 1, hstartp1_lt_n⟩ : Fin n) := by
          ext
          rfl
        have hne21Nat : start + 1 ≠ start := by omega
        have hne23Nat : start + 1 ≠ start + 2 := by omega
        have hne21 : (⟨start + 1, hstartp1_lt_n⟩ : Fin n) ≠ (⟨start, hstart_lt_n⟩ : Fin n) := by
          intro h
          apply hne21Nat
          simpa using congrArg Fin.val h
        have hne23 : (⟨start + 1, hstartp1_lt_n⟩ : Fin n) ≠ (⟨start + 2, hx⟩ : Fin n) := by
          intro h
          apply hne23Nat
          simpa using congrArg Fin.val h
  
        have hfin :
            (Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                (⟨start + 1, ht⟩ : Fin n)
              = (⟨start - 1, hstartm1_lt_n⟩ : Fin n) := by
          rw [hperm]
          -- inner swap fixes `start+1`, outer swap sends it to `start-1`
          simp [Equiv.Perm.mul_apply, hxFin, Equiv.swap_apply_of_ne_of_ne hne21 hne23]
  
        have hval :
            ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                  (⟨start + 1, ht⟩ : Fin n)).1 = start - 1 := by
          simpa using congrArg Fin.val hfin
        simpa [pairActionVal] using hval
  
      · by_cases h0 : t = start
        · subst t
          have hxFin : (⟨start, ht⟩ : Fin n) = (⟨start, hstart_lt_n⟩ : Fin n) := by
            ext
            rfl
          have hne30Nat : start + 2 ≠ start - 1 := by omega
          have hne32Nat : start + 2 ≠ start + 1 := by omega
          have hne30 : (⟨start + 2, hx⟩ : Fin n) ≠ (⟨start - 1, hstartm1_lt_n⟩ : Fin n) := by
            intro h
            apply hne30Nat
            simpa using congrArg Fin.val h
          have hne32 : (⟨start + 2, hx⟩ : Fin n) ≠ (⟨start + 1, hstartp1_lt_n⟩ : Fin n) := by
            intro h
            apply hne32Nat
            simpa using congrArg Fin.val h
  
          have hfin :
              (Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                  (⟨start, ht⟩ : Fin n)
                = (⟨start + 2, hx⟩ : Fin n) := by
            rw [hperm]
            simp [Equiv.Perm.mul_apply, hxFin, Equiv.swap_apply_of_ne_of_ne hne30 hne32]
  
          have hval :
              ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                    (⟨start, ht⟩ : Fin n)).1 = start + 2 := by
            simpa using congrArg Fin.val hfin
          simpa [pairActionVal] using hval
  
        · by_cases hm1 : t = start - 1
          · subst t
            have hxFin : (⟨start - 1, ht⟩ : Fin n) = (⟨start - 1, hstartm1_lt_n⟩ : Fin n) := by
              ext
              rfl
            have hne01Nat : start - 1 ≠ start := by omega
            have hne03Nat : start - 1 ≠ start + 2 := by omega
            have hne01 : (⟨start - 1, hstartm1_lt_n⟩ : Fin n) ≠ (⟨start, hstart_lt_n⟩ : Fin n) := by
              intro h
              apply hne01Nat
              simpa using congrArg Fin.val h
            have hne03 : (⟨start - 1, hstartm1_lt_n⟩ : Fin n) ≠ (⟨start + 2, hx⟩ : Fin n) := by
              intro h
              apply hne03Nat
              simpa using congrArg Fin.val h
  
            have hfin :
                (Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                    (⟨start - 1, ht⟩ : Fin n)
                  = (⟨start + 1, hstartp1_lt_n⟩ : Fin n) := by
              rw [hperm]
              simp [Equiv.Perm.mul_apply, hxFin, Equiv.swap_apply_of_ne_of_ne hne01 hne03]
  
            have hval :
                ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                      (⟨start - 1, ht⟩ : Fin n)).1 = start + 1 := by
              simpa using congrArg Fin.val hfin
            have hpair : pairActionVal start (start - 1) = start + 1 := by
              simp [pairActionVal,
                show start - 1 ≠ start + 2 by omega,
                show start - 1 ≠ start + 1 by omega,
                show start - 1 ≠ start by omega]
            simpa [hpair] using hval
  
          ·
            -- outside the four special points, the product of disjoint swaps fixes `t`
            have hne_t_m1 : (⟨t, ht⟩ : Fin n) ≠ (⟨start - 1, hstartm1_lt_n⟩ : Fin n) := by
              intro h
              apply hm1
              simpa using congrArg Fin.val h
            have hne_t_p1 : (⟨t, ht⟩ : Fin n) ≠ (⟨start + 1, hstartp1_lt_n⟩ : Fin n) := by
              intro h
              apply h1
              simpa using congrArg Fin.val h
            have hne_t_0 : (⟨t, ht⟩ : Fin n) ≠ (⟨start, hstart_lt_n⟩ : Fin n) := by
              intro h
              apply h0
              simpa using congrArg Fin.val h
            have hne_t_p2 : (⟨t, ht⟩ : Fin n) ≠ (⟨start + 2, hx⟩ : Fin n) := by
              intro h
              apply h2
              simpa using congrArg Fin.val h
  
            have hfin :
                (Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                    (⟨t, ht⟩ : Fin n)
                  = (⟨t, ht⟩ : Fin n) := by
              rw [hperm]
              simp [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hne_t_m1 hne_t_p1,
                Equiv.swap_apply_of_ne_of_ne hne_t_0 hne_t_p2]
  
            have hval :
                ((Adj3Eval n hn3 [Fin.ofNat' (n - 2) start, Fin.ofNat' (n - 2) (start - 1)])
                      (⟨t, ht⟩ : Fin n)).1 = t := by
              simpa using congrArg Fin.val hfin
            simpa [pairActionVal, h2, h1, h0, hm1] using hval
