import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.ceilHalf
import Cayley4.ceilHalf_add_two_le
import Cayley4.leftInvCount
import Cayley4.potential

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

theorem potential_step (n : ℕ) (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin (n - 2)) :
  potential n (π * adj3Perm n hn i) ≤ potential n π + 1 := by
    classical
    set a : Fin n := adj3Pos0 n hn i with ha
    set b : Fin n := adj3Pos1 n hn i with hb
    set c : Fin n := adj3Pos2 n hn i with hc
    have hva : (a : ℕ) = i.1 := by simpa [a, adj3Pos0]
    have hvb : (b : ℕ) = i.1 + 1 := by simpa [b, adj3Pos1]
    have hvc : (c : ℕ) = i.1 + 2 := by simpa [c, adj3Pos2]
  
    have hab : a ≠ b := by
      intro h
      have : (a : ℕ) = (b : ℕ) := by simpa using congrArg (fun x : Fin n => (x : ℕ)) h
      omega
    have hac : a ≠ c := by
      intro h
      have : (a : ℕ) = (c : ℕ) := by simpa using congrArg (fun x : Fin n => (x : ℕ)) h
      omega
    have hbc : b ≠ c := by
      intro h
      have : (b : ℕ) = (c : ℕ) := by simpa using congrArg (fun x : Fin n => (x : ℕ)) h
      omega
    have hba : b ≠ a := hab.symm
    have hca : c ≠ a := hac.symm
    have hcb : c ≠ b := hbc.symm
  
    have hablt : a < b := by
      have : (a : ℕ) < (b : ℕ) := by
        simpa [hva, hvb] using (Nat.lt_succ_self i.1)
      exact this
    have hbclt : b < c := by
      have : (b : ℕ) < (c : ℕ) := by
        simpa [hvb, hvc] using (Nat.lt_succ_self (i.1 + 1))
      exact this
    have haclt : a < c := lt_trans hablt hbclt
  
    let τ : Equiv.Perm (Fin n) := adj3Perm n hn i
    have hτa : τ a = b := by
      simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, hba, hbc]
    have hτb : τ b = c := by
      simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, hab, hca]
    have hτc : τ c = a := by
      simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, hca, hcb]
  
    have ceilHalf_mono : ∀ {x y : ℕ}, x ≤ y → ceilHalf x ≤ ceilHalf y := by
      intro x y hxy
      dsimp [ceilHalf]
      exact Nat.div_le_div_right (c := 2) (Nat.add_le_add_right hxy 1)
  
    let term (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ := ceilHalf (leftInvCount n σ j)
  
    have hterm : ∀ j : Fin n,
        term (π * τ) j ≤ term π (τ j) + (if j = c then 1 else 0) := by
      intro j
      by_cases hja : j = a
      · subst hja
        have hcount : leftInvCount n (π * τ) a ≤ leftInvCount n π b := by
          dsimp [leftInvCount]
          have hsub : (Finset.univ.filter fun x : Fin n => x < a ∧ (π * τ) x > (π * τ) a) ⊆
              (Finset.univ.filter fun x : Fin n => x < b ∧ π x > π b) := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨-, hx⟩
            rcases hx with ⟨hxa, hxcomp⟩
            have hxb : x < b := lt_trans hxa hablt
            have hxneA : x ≠ a := ne_of_lt hxa
            have hxneB : x ≠ b := ne_of_lt hxb
            have hxneC : x ≠ c := ne_of_lt (lt_trans hxa haclt)
            have hτx : τ x = x := by
              simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                Equiv.swap_apply_def, hxneA, hxneB, hxneC]
            have hxcomp' : π x > π b := by
              simpa [Equiv.Perm.mul_apply, hτx, hτa] using hxcomp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨hxb, hxcomp'⟩⟩
          exact Finset.card_le_card hsub
        have hce : term (π * τ) a ≤ term π (τ a) := by
          simpa [term, hτa] using ceilHalf_mono hcount
        simpa [term, hτa, if_neg hac] using hce
  
      · by_cases hjb : j = b
        · subst hjb
          have hcount : leftInvCount n (π * τ) b ≤ leftInvCount n π c := by
            dsimp [leftInvCount]
            let Safter : Finset (Fin n) :=
              Finset.univ.filter fun x : Fin n => x < b ∧ (π * τ) x > (π * τ) b
            let Sbefore : Finset (Fin n) :=
              Finset.univ.filter fun x : Fin n => x < c ∧ π x > π c
            have hmaps : Set.MapsTo τ (Safter : Set (Fin n)) (Sbefore : Set (Fin n)) := by
              intro x hx
              have hxfin : x ∈ Safter := by simpa using hx
              have hx' : x < b ∧ (π * τ) x > (π * τ) b := (Finset.mem_filter.mp hxfin).2
              rcases hx' with ⟨hxb, hxcomp⟩
              have hxcomp' : π (τ x) > π c := by
                simpa [Equiv.Perm.mul_apply, hτb] using hxcomp
              have hτx_lt_c : τ x < c := by
                by_cases hxa' : x = a
                · subst hxa'
                  simpa [hτa] using hbclt
                · have hx_lt_a : x < a := by
                    have hxval_lt : (x : ℕ) < i.1 + 1 := by
                      simpa [hvb] using (show (x : ℕ) < (b : ℕ) from hxb)
                    have hxval_ne : (x : ℕ) ≠ i.1 := by
                      intro hxeq
                      apply hxa'
                      apply Fin.ext
                      simpa [hva, hxeq]
                    have hxval_lt_i : (x : ℕ) < i.1 := by omega
                    have : (x : ℕ) < (a : ℕ) := by simpa [hva] using hxval_lt_i
                    exact this
                  have hxneB : x ≠ b := ne_of_lt hxb
                  have hxneC : x ≠ c := ne_of_lt (lt_trans (lt_trans hx_lt_a hablt) hbclt)
                  have hτx : τ x = x := by
                    simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                      Equiv.swap_apply_def, hxa', hxneB, hxneC]
                  simpa [hτx] using lt_trans hx_lt_a haclt
              have : τ x ∈ Sbefore := by
                apply Finset.mem_filter.mpr
                exact ⟨Finset.mem_univ _, ⟨hτx_lt_c, hxcomp'⟩⟩
              simpa using this
            have hinj : (Safter : Set (Fin n)).InjOn τ := by
              intro x hx y hy hxy
              exact τ.injective hxy
            have hcard : Safter.card ≤ Sbefore.card := by
              simpa using Finset.card_le_card_of_injOn τ hmaps hinj
            simpa [Safter, Sbefore] using hcard
          have hce : term (π * τ) b ≤ term π (τ b) := by
            simpa [term, hτb] using ceilHalf_mono hcount
          simpa [term, hτb, if_neg hbc] using hce
  
        · by_cases hjc : j = c
          · subst hjc
            have hcount : leftInvCount n (π * τ) c ≤ leftInvCount n π a + 2 := by
              dsimp [leftInvCount]
              let Safter : Finset (Fin n) :=
                Finset.univ.filter fun x : Fin n => x < c ∧ (π * τ) x > (π * τ) c
              let Sbase : Finset (Fin n) :=
                Finset.univ.filter fun x : Fin n => x < a ∧ π x > π a
              have hsub : Safter ⊆ Sbase ∪ ({a, b} : Finset (Fin n)) := by
                intro x hx
                have hx' : x < c ∧ (π * τ) x > (π * τ) c := (Finset.mem_filter.mp hx).2
                rcases hx' with ⟨hxc, hxcomp⟩
                by_cases hxa' : x < a
                · have hxneA : x ≠ a := ne_of_lt hxa'
                  have hxneB : x ≠ b := ne_of_lt (lt_trans hxa' hablt)
                  have hxneC : x ≠ c := ne_of_lt (lt_trans hxa' haclt)
                  have hτx : τ x = x := by
                    simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                      Equiv.swap_apply_def, hxneA, hxneB, hxneC]
                  have hxcomp' : π x > π a := by
                    simpa [Equiv.Perm.mul_apply, hτx, hτc] using hxcomp
                  have hxbase : x ∈ Sbase :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxa', hxcomp'⟩⟩
                  exact Finset.mem_union.mpr (Or.inl hxbase)
                · have hxle : (x : ℕ) ≤ i.1 + 1 := by
                    have : (x : ℕ) < i.1 + 2 := by
                      simpa [hvc] using (show (x : ℕ) < (c : ℕ) from hxc)
                    omega
                  have hxval_cases : (x : ℕ) = i.1 ∨ (x : ℕ) = i.1 + 1 := by
                    omega
                  have hx_eq_a_or_b : x = a ∨ x = b := by
                    cases hxval_cases with
                    | inl hxi =>
                        left
                        apply Fin.ext
                        simpa [hva, hxi]
                    | inr hxi =>
                        right
                        apply Fin.ext
                        simpa [hvb, hxi]
                  have : x ∈ ({a, b} : Finset (Fin n)) := by
                    rcases hx_eq_a_or_b with rfl | rfl <;> simp
                  exact Finset.mem_union.mpr (Or.inr this)
              have hcardle : Safter.card ≤ (Sbase ∪ ({a, b} : Finset (Fin n))).card :=
                Finset.card_le_card hsub
              have hcardle' : (Sbase ∪ ({a, b} : Finset (Fin n))).card ≤ Sbase.card + ({a, b} : Finset (Fin n)).card :=
                Finset.card_union_le _ _
              have hpair : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
              have : Safter.card ≤ Sbase.card + 2 := by
                calc
                  Safter.card ≤ (Sbase ∪ ({a, b} : Finset (Fin n))).card := hcardle
                  _ ≤ Sbase.card + ({a, b} : Finset (Fin n)).card := hcardle'
                  _ = Sbase.card + 2 := by simp [hpair]
              simpa [Safter, Sbase, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
            have ht : ceilHalf (leftInvCount n (π * τ) c) ≤ ceilHalf (leftInvCount n π a + 2) :=
              ceilHalf_mono hcount
            have ht' : ceilHalf (leftInvCount n π a + 2) ≤ ceilHalf (leftInvCount n π a) + 1 :=
              ceilHalf_add_two_le (leftInvCount n π a)
            have hce : term (π * τ) c ≤ term π (τ c) + 1 := by
              have : ceilHalf (leftInvCount n (π * τ) c) ≤ ceilHalf (leftInvCount n π a) + 1 :=
                le_trans ht ht'
              simpa [term, hτc, Nat.add_assoc] using this
            simpa [term, hτc, if_pos rfl, Nat.add_assoc] using hce
  
          ·
            have hjneA : j ≠ a := hja
            have hjneB : j ≠ b := hjb
            have hjneC : j ≠ c := hjc
            have hτj : τ j = j := by
              simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                Equiv.swap_apply_def, hjneA, hjneB, hjneC]
            have hj_cases : j < a ∨ c < j := by
              by_cases hjlt : j < a
              · exact Or.inl hjlt
              · have haj : a < j := lt_of_le_of_ne (le_of_not_gt hjlt) (Ne.symm hjneA)
                refine Or.inr ?_
                by_contra hnot
                have hjle : j ≤ c := le_of_not_gt hnot
                have hjcases : (j : ℕ) = i.1 + 1 ∨ (j : ℕ) = i.1 + 2 := by
                  have hjval_le : (j : ℕ) ≤ i.1 + 2 := by
                    have : (j : ℕ) ≤ (c : ℕ) := hjle
                    simpa [hvc] using this
                  have hjval_gt : i.1 < (j : ℕ) := by
                    have : (a : ℕ) < (j : ℕ) := haj
                    simpa [hva] using this
                  omega
                cases hjcases with
                | inl hj1 =>
                    have : j = b := by
                      apply Fin.ext
                      simpa [hvb, hj1]
                    exact hjneB this
                | inr hj2 =>
                    have : j = c := by
                      apply Fin.ext
                      simpa [hvc, hj2]
                    exact hjneC this
            have hcount_eq : leftInvCount n (π * τ) j = leftInvCount n π j := by
              dsimp [leftInvCount]
              rcases hj_cases with hjlt | hcj
              · apply congrArg Finset.card
                ext x
                by_cases hxj : x < j
                · have hxa' : x < a := lt_trans hxj hjlt
                  have hxneA : x ≠ a := ne_of_lt hxa'
                  have hxneB : x ≠ b := ne_of_lt (lt_trans hxa' hablt)
                  have hxneC : x ≠ c := ne_of_lt (lt_trans hxa' haclt)
                  have hτx : τ x = x := by
                    simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                      Equiv.swap_apply_def, hxneA, hxneB, hxneC]
                  simp [hxj, Equiv.Perm.mul_apply, hτx, hτj]
                · simp [hxj]
              ·
                let Safter : Finset (Fin n) :=
                  Finset.univ.filter fun x : Fin n => x < j ∧ (π * τ) x > (π * τ) j
                let Sbefore : Finset (Fin n) :=
                  Finset.univ.filter fun x : Fin n => x < j ∧ π x > π j
                have ha_lt_j : a < j := lt_trans haclt hcj
                have hb_lt_j : b < j := lt_trans hbclt hcj
                have hstab : ∀ {x : Fin n}, x < j → τ x < j := by
                  intro x hx
                  by_cases hxa' : x = a
                  · subst hxa'
                    simpa [hτa] using hb_lt_j
                  · by_cases hxb' : x = b
                    · subst hxb'
                      simpa [hτb] using hcj
                    · by_cases hxc' : x = c
                      · subst hxc'
                        simpa [hτc] using ha_lt_j
                      · have hfix : τ x = x := by
                          simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                            Equiv.swap_apply_def, hxa', hxb', hxc']
                        simpa [hfix] using hx
                have hstab_symm : ∀ {x : Fin n}, x < j → τ.symm x < j := by
                  intro x hx
                  by_cases hxa' : x = a
                  · subst hxa'
                    have hsymm : τ.symm a = c := by
                      apply τ.injective
                      simpa [hτc] using (τ.apply_symm_apply a)
                    simpa [hsymm] using hcj
                  · by_cases hxb' : x = b
                    · subst hxb'
                      have hsymm : τ.symm b = a := by
                        apply τ.injective
                        simpa [hτa] using (τ.apply_symm_apply b)
                      simpa [hsymm] using ha_lt_j
                    · by_cases hxc' : x = c
                      · subst hxc'
                        have hsymm : τ.symm c = b := by
                          apply τ.injective
                          simpa [hτb] using (τ.apply_symm_apply c)
                        simpa [hsymm] using hb_lt_j
                      · have hfixτ : τ x = x := by
                          simp [τ, adj3Perm, ha.symm, hb.symm, hc.symm, Equiv.Perm.mul_apply,
                            Equiv.swap_apply_def, hxa', hxb', hxc']
                        have hfix : τ.symm x = x := by
                          apply τ.injective
                          simpa [hfixτ] using (τ.apply_symm_apply x)
                        simpa [hfix] using hx
                have hcard : Safter.card = Sbefore.card := by
                  classical
                  refine Finset.card_bij' (fun x hx => τ x) (fun x hx => τ.symm x) ?_ ?_ ?_ ?_
                  · intro x hx
                    have hx' : x < j ∧ (π * τ) x > (π * τ) j := (Finset.mem_filter.mp hx).2
                    rcases hx' with ⟨hxj, hxcomp⟩
                    have hxj' : τ x < j := hstab hxj
                    have hxcomp' : π (τ x) > π j := by
                      simpa [Equiv.Perm.mul_apply, hτj] using hxcomp
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxj', hxcomp'⟩⟩
                  · intro x hx
                    have hx' : x < j ∧ π x > π j := (Finset.mem_filter.mp hx).2
                    rcases hx' with ⟨hxj, hxcomp⟩
                    have hxj' : τ.symm x < j := hstab_symm hxj
                    have hxcomp' : (π * τ) (τ.symm x) > (π * τ) j := by
                      simpa [Equiv.Perm.mul_apply, hτj] using hxcomp
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxj', hxcomp'⟩⟩
                  · intro x hx
                    simp
                  · intro x hx
                    simp
                simpa [Safter, Sbefore] using hcard
            have hle : leftInvCount n (π * τ) j ≤ leftInvCount n π j := le_of_eq hcount_eq
            have hce : term (π * τ) j ≤ term π (τ j) := by
              simpa [term, hτj] using ceilHalf_mono hle
            simpa [term, hτj, if_neg hjneC] using hce
  
    have hsum : potential n (π * τ) ≤
        Finset.univ.sum (fun j : Fin n => term π (τ j) + (if j = c then 1 else 0)) := by
      simp [potential, term]
      refine Finset.sum_le_sum ?_
      intro j hj
      simpa using hterm j
  
    have hperm : Finset.univ.sum (fun j : Fin n => term π (τ j)) = potential n π := by
      have : (∑ j : Fin n, term π (τ j)) = ∑ j : Fin n, term π j := by
        simpa using (Equiv.sum_comp τ (fun j : Fin n => term π j))
      simpa [potential] using this
  
    calc
      potential n (π * τ)
          ≤ Finset.univ.sum (fun j : Fin n => term π (τ j) + (if j = c then 1 else 0)) := hsum
      _ = Finset.univ.sum (fun j : Fin n => term π (τ j)) +
            Finset.univ.sum (fun j : Fin n => (if j = c then 1 else 0)) := by
            simpa using (Finset.sum_add_distrib :
              (Finset.univ.sum (fun j : Fin n => term π (τ j) + (if j = c then 1 else 0))) =
                Finset.univ.sum (fun j : Fin n => term π (τ j)) +
                  Finset.univ.sum (fun j : Fin n => (if j = c then 1 else 0)))
      _ = potential n π + 1 := by
            simp [hperm]
