import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.ceilHalf
import Cayley4.leftInvCount
import Cayley4.potential
import Cayley4.potential_step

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

theorem potential_eval_le_length (n : ℕ) (hn : 3 ≤ n) (w : Adj3Word n) :
  potential n (Adj3Eval n hn w) ≤ w.length := by
    classical
    -- A general bound for any starting permutation.
    have hfold : ∀ (w : Adj3Word n) (π : Equiv.Perm (Fin n)),
        potential n (w.foldl (fun g i => g * adj3Perm n hn i) π) ≤ potential n π + w.length := by
      intro w
      induction w with
      | nil =>
          intro π
          simp
      | cons i w ih =>
          intro π
          have hs : potential n (π * adj3Perm n hn i) ≤ potential n π + 1 :=
            potential_step n hn π i
          have ih' :
              potential n (w.foldl (fun g i => g * adj3Perm n hn i) (π * adj3Perm n hn i))
                ≤ potential n (π * adj3Perm n hn i) + w.length :=
            ih (π * adj3Perm n hn i)
          have hs' : potential n (π * adj3Perm n hn i) + w.length ≤ (potential n π + 1) + w.length :=
            Nat.add_le_add_right hs w.length
          have hcomb :
              potential n (w.foldl (fun g i => g * adj3Perm n hn i) (π * adj3Perm n hn i))
                ≤ (potential n π + 1) + w.length :=
            le_trans ih' hs'
          -- rewrite the foldl on cons and clean up arithmetic
          simpa [List.foldl, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcomb
  
    -- potential of the identity permutation is zero
    have hone : potential n (1 : Equiv.Perm (Fin n)) = 0 := by
      classical
      have hceil0 : ceilHalf 0 = 0 := by
        decide
      have hcard : ∀ j : Fin n, leftInvCount n (1 : Equiv.Perm (Fin n)) j = 0 := by
        intro j
        unfold leftInvCount
        -- show the filtered set is empty, hence has card 0
        -- (use a card=0 characterization to avoid rewriting the finset itself)
        refine (Finset.card_filter_eq_zero_iff (s := (Finset.univ : Finset (Fin n)))
          (p := fun i : Fin n => i < j ∧ ( (1 : Equiv.Perm (Fin n)) i) > ( (1 : Equiv.Perm (Fin n)) j))).2 ?_
        intro i hi
        intro h
        have hij : i < j := h.1
        have hji : j < i := by
          have : i > j := by
            simpa using h.2
          simpa [gt_iff_lt] using this
        exact lt_asymm hij hji
      unfold potential
      simp [hcard, hceil0]
  
    -- apply the general fold bound to the identity start
    have hw : potential n (Adj3Eval n hn w) ≤ potential n (1 : Equiv.Perm (Fin n)) + w.length := by
      simpa [Adj3Eval] using hfold w (1 : Equiv.Perm (Fin n))
    -- finish
    simpa [hone] using hw
  
