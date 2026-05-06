import Mathlib
import Cayley4.ceilHalf
import Cayley4.leftInvCount
import Cayley4.potential
import Cayley4.potential_revPerm
import Cayley4.swap12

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

lemma _h63318_leftInvCount_revPerm_eq (n : ℕ) (j : Fin n) :
    leftInvCount n (Fin.revPerm : Equiv.Perm (Fin n)) j = (j : ℕ) := by
  classical
  unfold leftInvCount
  have hrev : ∀ {a b : Fin n},
      ((Fin.revPerm : Equiv.Perm (Fin n)) a > (Fin.revPerm : Equiv.Perm (Fin n)) b) ↔ a < b := by
    intro a b
    simpa [Fin.revPerm_apply] using (Fin.rev_strictAnti.lt_iff_lt (a := b) (b := a))
  have hset :
      Finset.univ.filter
          (fun i : Fin n => i < j ∧
            ((Fin.revPerm : Equiv.Perm (Fin n)) i > (Fin.revPerm : Equiv.Perm (Fin n)) j))
        = Finset.univ.filter (fun i : Fin n => i < j) := by
    ext i
    simp [hrev, and_left_comm, and_assoc, and_comm]
  have hIio : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
    simpa using (Finset.filter_gt_eq_Iio (a := j))
  simpa [hset, hIio] using (Fin.card_Iio (b := j))

theorem potential_revPerm_mul_swap12 (n : ℕ) (hn : 3 ≤ n) : potential n ((Fin.revPerm : Equiv.Perm (Fin n)) * swap12 n hn) = n^2 / 4 := by
    classical
    let one : Fin n := ⟨1, lt_of_lt_of_le (by decide : (1 : ℕ) < 3) hn⟩
    let two : Fin n := ⟨2, lt_of_lt_of_le (by decide : (2 : ℕ) < 3) hn⟩
    let zero : Fin n := ⟨0, lt_of_lt_of_le (by decide : (0 : ℕ) < 3) hn⟩
  
    let τ : Equiv.Perm (Fin n) := Equiv.swap one two
    have hswap : swap12 n hn = τ := by rfl
  
    have hrev : ∀ {a b : Fin n},
        ((Fin.revPerm : Equiv.Perm (Fin n)) a > (Fin.revPerm : Equiv.Perm (Fin n)) b) ↔ a < b := by
      intro a b
      simpa [Fin.revPerm_apply] using (Fin.rev_strictAnti.lt_iff_lt (a := b) (b := a))
  
    have hone_two : one < two := by
      apply (Fin.val_fin_lt).1
      simp [one, two]
    have hzero_one : zero < one := by
      apply (Fin.val_fin_lt).1
      simp [zero, one]
    have hzero_two : zero < two := by
      apply (Fin.val_fin_lt).1
      simp [zero, two]
  
    have leftInvCount_mul (j : Fin n) :
        leftInvCount n ((Fin.revPerm : Equiv.Perm (Fin n)) * τ) j =
          (Finset.univ.filter (fun i : Fin n => i < j ∧ τ i < τ j)).card := by
      unfold leftInvCount
      simp [Equiv.Perm.mul_apply, hrev]
  
    have hpot : potential n ((Fin.revPerm : Equiv.Perm (Fin n)) * swap12 n hn)
        = potential n (Fin.revPerm : Equiv.Perm (Fin n)) := by
      have hpot' : potential n ((Fin.revPerm : Equiv.Perm (Fin n)) * τ)
          = potential n (Fin.revPerm : Equiv.Perm (Fin n)) := by
        unfold potential
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjrev : leftInvCount n (Fin.revPerm : Equiv.Perm (Fin n)) j = (j : ℕ) :=
          _h63318_leftInvCount_revPerm_eq (n := n) j
  
        have hleft : leftInvCount n ((Fin.revPerm : Equiv.Perm (Fin n)) * τ) j =
            (if j = two then 1 else (j : ℕ)) := by
          by_cases hjtwo : j = two
          · subst hjtwo
            have hτtwo : τ two = one := by simp [τ]
            have hτone : τ one = two := by simp [τ]
            have hτzero : τ zero = zero := by
              have hz1 : zero ≠ one := by
                intro h
                have : (0 : ℕ) = 1 := by simpa [zero, one] using congrArg (fun x : Fin n => (x : ℕ)) h
                exact Nat.zero_ne_one this
              have hz2 : zero ≠ two := by
                intro h
                have : (0 : ℕ) = 2 := by simpa [zero, two] using congrArg (fun x : Fin n => (x : ℕ)) h
                exact Nat.succ_ne_zero 1 (by simpa using this.symm)
              simpa [τ, Equiv.swap_apply_of_ne_of_ne, hz1, hz2]
  
            -- rewrite to the `τ`-filter and compute it as a singleton
            rw [leftInvCount_mul (j := two)]
            have hset :
                Finset.univ.filter (fun i : Fin n => i < two ∧ τ i < τ two) = ({zero} : Finset (Fin n)) := by
              ext i
              -- unfold membership
              simp [Finset.mem_filter, Finset.mem_singleton]
              by_cases hi0 : i = zero
              · subst hi0
                constructor
                · intro _; rfl
                · intro _
                  refine ⟨hzero_two, ?_⟩
                  -- `τ zero = zero < one = τ two`
                  simpa [hτzero, hτtwo] using hzero_one
              · have hnot : ¬ (i < two ∧ τ i < τ two) := by
                  intro h
                  have hitwo : i < two := h.1
                  have hival_lt2 : (i : ℕ) < 2 := by
                    simpa [two] using (Fin.val_fin_lt).2 hitwo
                  have hival_le1 : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (by simpa using hival_lt2)
                  have hival_ne0 : (i : ℕ) ≠ 0 := by
                    intro h0
                    apply hi0
                    apply Fin.ext
                    simpa [zero] using h0
                  have hival_ge1 : (1 : ℕ) ≤ (i : ℕ) := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hival_ne0)
                  have hival_eq1 : (i : ℕ) = 1 := le_antisymm hival_le1 hival_ge1
                  have hi1 : i = one := by
                    apply Fin.ext
                    simpa [one] using hival_eq1
                  subst hi1
                  -- now `τ one = two` so `τ one < τ two` is `two < one`, impossible
                  have : ¬ τ one < τ two := by
                    simpa [hτone, hτtwo] using (not_lt_of_ge (le_of_lt hone_two))
                  exact this h.2
                constructor
                · intro h
                  exact False.elim (hnot h)
                · intro h
                  exact False.elim (hi0 h)
            rw [hset]
            simp
          · -- `j ≠ 2`
            have hτlt : ∀ {i : Fin n}, i < j → τ i < τ j := by
              intro i hij
              by_cases hjone : j = one
              · subst hjone
                have hi1 : i ≠ one := ne_of_lt hij
                have hi2 : i ≠ two := by
                  intro h
                  subst h
                  have : (two : ℕ) < (one : ℕ) := (Fin.val_fin_lt).2 hij
                  simp [two, one] at this
                have hτi : τ i = i := by
                  simpa [τ, Equiv.swap_apply_of_ne_of_ne, hi1, hi2]
                have hτj : τ one = two := by simp [τ]
                have hi_lt_two : i < two := lt_trans hij hone_two
                simpa [hτi, hτj] using hi_lt_two
              · have hτj : τ j = j := by
                  simpa [τ, Equiv.swap_apply_of_ne_of_ne, hjone, hjtwo]
                by_cases hi1 : i = one
                · subst hi1
                  have honej : one < j := hij
                  have hval1 : (one : ℕ) < (j : ℕ) := (Fin.val_fin_lt).2 honej
                  have hval2 : (2 : ℕ) ≤ (j : ℕ) := Nat.succ_le_iff.mpr (by simpa [one] using hval1)
                  have htwo_le : two ≤ j := (Fin.val_fin_le).1 (by simpa [two] using hval2)
                  have htwo_lt : two < j := lt_of_le_of_ne htwo_le (Ne.symm hjtwo)
                  have hτi : τ one = two := by simp [τ]
                  simpa [hτi, hτj] using htwo_lt
                · by_cases hi2 : i = two
                  · subst hi2
                    have honej : one < j := lt_trans hone_two hij
                    have hτi : τ two = one := by simp [τ]
                    simpa [hτi, hτj] using honej
                  · have hτi : τ i = i := by
                      simpa [τ, Equiv.swap_apply_of_ne_of_ne, hi1, hi2]
                    simpa [hτi, hτj] using hij
  
            rw [leftInvCount_mul (j := j)]
            have hpred : ∀ i : Fin n, (i < j ∧ τ i < τ j) ↔ i < j := by
              intro i
              constructor
              · intro h; exact h.1
              · intro hij; exact ⟨hij, hτlt hij⟩
            have hset :
                Finset.univ.filter (fun i : Fin n => i < j ∧ τ i < τ j)
                  = Finset.univ.filter (fun i : Fin n => i < j) := by
              ext i
              simp [Finset.mem_filter, hpred i]
            have hIio : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
              simpa using (Finset.filter_gt_eq_Iio (a := j))
            have hcard : (Finset.univ.filter (fun i : Fin n => i < j)).card = (j : ℕ) := by
              simpa [hIio] using (Fin.card_Iio (b := j))
            -- close
            have : (Finset.univ.filter (fun i : Fin n => i < j ∧ τ i < τ j)).card = (j : ℕ) := by
              simpa [hset] using hcard
            simpa [hjtwo] using this
  
        have : ceilHalf (leftInvCount n ((Fin.revPerm : Equiv.Perm (Fin n)) * τ) j)
            = ceilHalf (leftInvCount n (Fin.revPerm : Equiv.Perm (Fin n)) j) := by
          by_cases hjtwo : j = two
          · subst hjtwo
            have hceil12 : ceilHalf 1 = ceilHalf 2 := by decide
            simpa [hleft, hjrev, two] using hceil12
          · have : leftInvCount n ((Fin.revPerm : Equiv.Perm (Fin n)) * τ) j = (j : ℕ) := by
              simpa [hjtwo] using hleft
            simpa [this, hjrev]
  
        simpa using this
  
      simpa [hswap] using hpot'
  
    simpa [hpot, potential_revPerm]
