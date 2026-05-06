import Mathlib
import Cayley4.FixesFirstTwo
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendAdd2Hom
import Cayley4.extendAdd2Hom_fixesFirstTwo
import Cayley4.shiftIdxAdd2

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

theorem extendAdd2Hom_adj3Perm (n : ℕ) (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (hn3' : 3 ≤ (n - 2)) (i : Fin ((n - 2) - 2)) :
  extendAdd2Hom n (adj3Perm (n - 2) hn3' i) = adj3Perm n hn3 (shiftIdxAdd2 n i) := by
    classical
    ext j
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 5) hn5
    have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 5) hn5
    by_cases hjlt2 : (j : ℕ) < 2
    ·
      have hfixL : (extendAdd2Hom n (adj3Perm (n - 2) hn3' i)) j = j := by
        simpa [FixesFirstTwo] using
          (extendAdd2Hom_fixesFirstTwo n (adj3Perm (n - 2) hn3' i) j hjlt2)
  
      have hneq0 : j ≠ adj3Pos0 n hn3 (shiftIdxAdd2 n i) := by
        intro h
        have hge : 2 ≤ (adj3Pos0 n hn3 (shiftIdxAdd2 n i) : Fin n).1 := by
          have : 2 ≤ i.1 + 2 := by
            simpa [Nat.add_comm] using (Nat.le_add_left 2 i.1)
          simpa [adj3Pos0, shiftIdxAdd2, hn4] using this
        have hlt : (adj3Pos0 n hn3 (shiftIdxAdd2 n i) : Fin n).1 < 2 := by
          simpa [h] using hjlt2
        exact Nat.not_lt_of_ge hge hlt
  
      have hneq1 : j ≠ adj3Pos1 n hn3 (shiftIdxAdd2 n i) := by
        intro h
        have hge : 2 ≤ (adj3Pos1 n hn3 (shiftIdxAdd2 n i) : Fin n).1 := by
          have : 2 ≤ i.1 + 3 := by omega
          simpa [adj3Pos1, shiftIdxAdd2, hn4, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
        have hlt : (adj3Pos1 n hn3 (shiftIdxAdd2 n i) : Fin n).1 < 2 := by
          simpa [h] using hjlt2
        exact Nat.not_lt_of_ge hge hlt
  
      have hneq2 : j ≠ adj3Pos2 n hn3 (shiftIdxAdd2 n i) := by
        intro h
        have hge : 2 ≤ (adj3Pos2 n hn3 (shiftIdxAdd2 n i) : Fin n).1 := by
          have : 2 ≤ i.1 + 4 := by omega
          simpa [adj3Pos2, shiftIdxAdd2, hn4, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
        have hlt : (adj3Pos2 n hn3 (shiftIdxAdd2 n i) : Fin n).1 < 2 := by
          simpa [h] using hjlt2
        exact Nat.not_lt_of_ge hge hlt
  
      have hfixR : (adj3Perm n hn3 (shiftIdxAdd2 n i)) j = j := by
        exact adj3Perm_apply_of_ne n hn3 (shiftIdxAdd2 n i) j hneq0 hneq1 hneq2
  
      simpa [hfixL, hfixR]
  
    ·
      have hjge : 2 ≤ (j : ℕ) := Nat.le_of_not_gt hjlt2
  
      -- helper lemmas: action of the small 3-cycle on any `Fin` with the right value
      have hsmall0_any : ∀ h : (i : ℕ) < n - 2,
          adj3Perm (n - 2) hn3' i ⟨(i : ℕ), h⟩ = adj3Pos1 (n - 2) hn3' i := by
        intro h
        have hx : (⟨(i : ℕ), h⟩ : Fin (n - 2)) = adj3Pos0 (n - 2) hn3' i := by
          apply Fin.ext
          simp [adj3Pos0]
        simpa [hx] using (adj3Perm_apply_pos0 (n - 2) hn3' i)
  
      have hsmall1_any : ∀ h : (i : ℕ) + 1 < n - 2,
          adj3Perm (n - 2) hn3' i ⟨(i : ℕ) + 1, h⟩ = adj3Pos2 (n - 2) hn3' i := by
        intro h
        have hx : (⟨(i : ℕ) + 1, h⟩ : Fin (n - 2)) = adj3Pos1 (n - 2) hn3' i := by
          apply Fin.ext
          simp [adj3Pos1, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        simpa [hx] using (adj3Perm_apply_pos1 (n - 2) hn3' i)
  
      have hsmall2_any : ∀ h : (i : ℕ) + 2 < n - 2,
          adj3Perm (n - 2) hn3' i ⟨(i : ℕ) + 2, h⟩ = adj3Pos0 (n - 2) hn3' i := by
        intro h
        have hx : (⟨(i : ℕ) + 2, h⟩ : Fin (n - 2)) = adj3Pos2 (n - 2) hn3' i := by
          apply Fin.ext
          simp [adj3Pos2, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        simpa [hx] using (adj3Perm_apply_pos2 (n - 2) hn3' i)
  
      by_cases hj0 : j = adj3Pos0 n hn3 (shiftIdxAdd2 n i)
      · subst hj0
        rw [adj3Perm_apply_pos0 n hn3 (shiftIdxAdd2 n i)]
        have hmem : 2 ≤ (adj3Pos0 n hn3 (shiftIdxAdd2 n i) : Fin n).1 := by
          have : 2 ≤ i.1 + 2 := by
            simpa [Nat.add_comm] using (Nat.le_add_left 2 i.1)
          simpa [adj3Pos0, shiftIdxAdd2, hn4] using this
        -- goal is in ℕ after coercion; simp closes
        simp [extendAdd2Hom, hn2, Equiv.Perm.ofSubtype_apply_of_mem, hmem, Equiv.permCongr_apply,
          shiftIdxAdd2, hn4, adj3Pos0, adj3Pos1, adj3Pos2,
          hsmall0_any, Nat.sub_add_cancel, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  
      ·
        by_cases hj1 : j = adj3Pos1 n hn3 (shiftIdxAdd2 n i)
        · subst hj1
          rw [adj3Perm_apply_pos1 n hn3 (shiftIdxAdd2 n i)]
          have hmem : 2 ≤ (adj3Pos1 n hn3 (shiftIdxAdd2 n i) : Fin n).1 := by
            have : 2 ≤ i.1 + 3 := by omega
            simpa [adj3Pos1, shiftIdxAdd2, hn4, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
          simp [extendAdd2Hom, hn2, Equiv.Perm.ofSubtype_apply_of_mem, hmem, Equiv.permCongr_apply,
            shiftIdxAdd2, hn4, adj3Pos0, adj3Pos1, adj3Pos2,
            hsmall1_any, Nat.sub_add_cancel, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  
        ·
          by_cases hj2 : j = adj3Pos2 n hn3 (shiftIdxAdd2 n i)
          · subst hj2
            rw [adj3Perm_apply_pos2 n hn3 (shiftIdxAdd2 n i)]
            have hmem : 2 ≤ (adj3Pos2 n hn3 (shiftIdxAdd2 n i) : Fin n).1 := by
              have : 2 ≤ i.1 + 4 := by omega
              simpa [adj3Pos2, shiftIdxAdd2, hn4, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
            simp [extendAdd2Hom, hn2, Equiv.Perm.ofSubtype_apply_of_mem, hmem, Equiv.permCongr_apply,
              shiftIdxAdd2, hn4, adj3Pos0, adj3Pos1, adj3Pos2,
              hsmall2_any, Nat.sub_add_cancel, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  
          ·
            have hfixR : adj3Perm n hn3 (shiftIdxAdd2 n i) j = j :=
              adj3Perm_apply_of_ne n hn3 (shiftIdxAdd2 n i) j hj0 hj1 hj2
  
            have hfixSmall_any : ∀ h : (j : ℕ) - 2 < n - 2,
                adj3Perm (n - 2) hn3' i ⟨(j : ℕ) - 2, h⟩ = ⟨(j : ℕ) - 2, h⟩ := by
              intro h
              let x : Fin (n - 2) := ⟨(j : ℕ) - 2, h⟩
              have hx0 : x ≠ adj3Pos0 (n - 2) hn3' i := by
                intro hx
                have : x.1 = (adj3Pos0 (n - 2) hn3' i : Fin (n - 2)).1 := by
                  simpa [x] using congrArg (fun z : Fin (n - 2) => z.1) hx
                have hsub : (j : ℕ) - 2 = i.1 := by
                  simpa [x, adj3Pos0] using this
                have : (j : ℕ) = i.1 + 2 := by omega
                have : j = adj3Pos0 n hn3 (shiftIdxAdd2 n i) := by
                  apply Fin.ext
                  simpa [adj3Pos0, shiftIdxAdd2, hn4, this]
                exact hj0 this
  
              have hx1 : x ≠ adj3Pos1 (n - 2) hn3' i := by
                intro hx
                have : x.1 = (adj3Pos1 (n - 2) hn3' i : Fin (n - 2)).1 := by
                  simpa [x] using congrArg (fun z : Fin (n - 2) => z.1) hx
                have hsub : (j : ℕ) - 2 = i.1 + 1 := by
                  simpa [x, adj3Pos1, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
                have : (j : ℕ) = i.1 + 3 := by omega
                have : j = adj3Pos1 n hn3 (shiftIdxAdd2 n i) := by
                  apply Fin.ext
                  simpa [adj3Pos1, shiftIdxAdd2, hn4, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, this]
                exact hj1 this
  
              have hx2 : x ≠ adj3Pos2 (n - 2) hn3' i := by
                intro hx
                have : x.1 = (adj3Pos2 (n - 2) hn3' i : Fin (n - 2)).1 := by
                  simpa [x] using congrArg (fun z : Fin (n - 2) => z.1) hx
                have hsub : (j : ℕ) - 2 = i.1 + 2 := by
                  simpa [x, adj3Pos2, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
                have : (j : ℕ) = i.1 + 4 := by omega
                have : j = adj3Pos2 n hn3 (shiftIdxAdd2 n i) := by
                  apply Fin.ext
                  simpa [adj3Pos2, shiftIdxAdd2, hn4, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, this]
                exact hj2 this
  
              simpa [x] using (adj3Perm_apply_of_ne (n - 2) hn3' i x hx0 hx1 hx2)
  
            have hfixL : extendAdd2Hom n (adj3Perm (n - 2) hn3' i) j = j := by
              apply Fin.ext
              have hjlt' : (j : ℕ) - 2 < n - 2 := by omega
              simp [extendAdd2Hom, hn2, Equiv.Perm.ofSubtype_apply_of_mem, hjge, Equiv.permCongr_apply,
                hjlt', hfixSmall_any, Nat.sub_add_cancel, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  
            simpa [hfixL, hfixR]
