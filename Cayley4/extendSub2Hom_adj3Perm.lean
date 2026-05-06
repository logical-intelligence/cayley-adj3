import Mathlib
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.extendSub2Hom
import Cayley4.liftIdxSub2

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

theorem extendSub2Hom_adj3Perm (n : ℕ) (hn : 3 ≤ n) (hn' : 3 ≤ (n - 2)) (i : Fin ((n - 2) - 2)) :
  extendSub2Hom n (adj3Perm (n - 2) hn' i) = adj3Perm n hn (liftIdxSub2 n i) := by
    classical
    ext j
    simp [extendSub2Hom, MonoidHom.comp_apply]
    by_cases hj : (j : ℕ) < n - 2
    · simp [Equiv.Perm.ofSubtype_apply_of_mem, hj, Equiv.permCongr_apply]
      let a0 : Fin n := adj3Pos0 n hn (liftIdxSub2 n i)
      let a1 : Fin n := adj3Pos1 n hn (liftIdxSub2 n i)
      let a2 : Fin n := adj3Pos2 n hn (liftIdxSub2 n i)
      let b0 : Fin (n - 2) := adj3Pos0 (n - 2) hn' i
      let b1 : Fin (n - 2) := adj3Pos1 (n - 2) hn' i
      let b2 : Fin (n - 2) := adj3Pos2 (n - 2) hn' i
      by_cases h0 : j = a0
      · subst h0
        have hR : adj3Perm n hn (liftIdxSub2 n i) a0 = a1 := by
          simpa [a0, a1] using adj3Perm_apply_pos0 n hn (liftIdxSub2 n i)
        have hJ : (⟨(a0 : ℕ), hj⟩ : Fin (n - 2)) = b0 := by
          apply Fin.ext
          simp [a0, b0, adj3Pos0, liftIdxSub2]
        have hL : adj3Perm (n - 2) hn' i (⟨(a0 : ℕ), hj⟩ : Fin (n - 2)) = b1 := by
          simpa [hJ, b0, b1] using adj3Perm_apply_pos0 (n - 2) hn' i
        simp [hL, hR]
        simp [a1, b1, adj3Pos1, liftIdxSub2]
      · by_cases h1 : j = a1
        · subst h1
          have hR : adj3Perm n hn (liftIdxSub2 n i) a1 = a2 := by
            simpa [a1, a2] using adj3Perm_apply_pos1 n hn (liftIdxSub2 n i)
          have hJ : (⟨(a1 : ℕ), hj⟩ : Fin (n - 2)) = b1 := by
            apply Fin.ext
            simp [a1, b1, adj3Pos1, liftIdxSub2]
          have hL : adj3Perm (n - 2) hn' i (⟨(a1 : ℕ), hj⟩ : Fin (n - 2)) = b2 := by
            simpa [hJ, b1, b2] using adj3Perm_apply_pos1 (n - 2) hn' i
          simp [hL, hR]
          simp [a2, b2, adj3Pos2, liftIdxSub2]
        · by_cases h2 : j = a2
          · subst h2
            have hR : adj3Perm n hn (liftIdxSub2 n i) a2 = a0 := by
              simpa [a2, a0] using adj3Perm_apply_pos2 n hn (liftIdxSub2 n i)
            have hJ : (⟨(a2 : ℕ), hj⟩ : Fin (n - 2)) = b2 := by
              apply Fin.ext
              simp [a2, b2, adj3Pos2, liftIdxSub2]
            have hL : adj3Perm (n - 2) hn' i (⟨(a2 : ℕ), hj⟩ : Fin (n - 2)) = b0 := by
              simpa [hJ, b2, b0] using adj3Perm_apply_pos2 (n - 2) hn' i
            simp [hL, hR]
            simp [a0, b0, adj3Pos0, liftIdxSub2]
          ·
            have hj0small : (⟨(j : ℕ), hj⟩ : Fin (n - 2)) ≠ b0 := by
              intro h
              apply h0
              apply Fin.ext
              have := congrArg Fin.val h
              simpa [a0, b0, adj3Pos0, liftIdxSub2] using this
            have hj1small : (⟨(j : ℕ), hj⟩ : Fin (n - 2)) ≠ b1 := by
              intro h
              apply h1
              apply Fin.ext
              have := congrArg Fin.val h
              simpa [a1, b1, adj3Pos1, liftIdxSub2] using this
            have hj2small : (⟨(j : ℕ), hj⟩ : Fin (n - 2)) ≠ b2 := by
              intro h
              apply h2
              apply Fin.ext
              have := congrArg Fin.val h
              simpa [a2, b2, adj3Pos2, liftIdxSub2] using this
            have hLfix : adj3Perm (n - 2) hn' i (⟨(j : ℕ), hj⟩ : Fin (n - 2)) = (⟨(j : ℕ), hj⟩ : Fin (n - 2)) :=
              adj3Perm_apply_of_ne (n - 2) hn' i (⟨(j : ℕ), hj⟩ : Fin (n - 2)) hj0small hj1small hj2small
            have hRfix : adj3Perm n hn (liftIdxSub2 n i) j = j :=
              adj3Perm_apply_of_ne n hn (liftIdxSub2 n i) j h0 h1 h2
            simpa [hLfix, hRfix]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hj]
      let a0 : Fin n := adj3Pos0 n hn (liftIdxSub2 n i)
      let a1 : Fin n := adj3Pos1 n hn (liftIdxSub2 n i)
      let a2 : Fin n := adj3Pos2 n hn (liftIdxSub2 n i)
      have hn2 : 2 ≤ n - 2 := le_trans (by decide : 2 ≤ 3) hn'
      have hi0 : (i : ℕ) < n - 2 :=
        lt_of_lt_of_le i.isLt (Nat.sub_le (n - 2) 2)
      have hi2 : (i : ℕ) + 2 < n - 2 := by
        have h := Nat.add_lt_add_right i.isLt 2
        simpa [Nat.sub_add_cancel hn2] using h
      have hi1 : (i : ℕ) + 1 < n - 2 := by
        exact lt_trans (Nat.lt_succ_self (i.1 + 1)) hi2
      have ha0lt : (a0 : ℕ) < n - 2 := by
        simpa [a0, adj3Pos0, liftIdxSub2] using hi0
      have ha2lt : (a2 : ℕ) < n - 2 := by
        simpa [a2, adj3Pos2, liftIdxSub2] using hi2
      have ha1lt : (a1 : ℕ) < n - 2 := by
        simpa [a1, adj3Pos1, liftIdxSub2] using hi1
      have hj0 : j ≠ a0 := by
        intro h
        apply hj
        simpa [h] using ha0lt
      have hj1 : j ≠ a1 := by
        intro h
        apply hj
        simpa [h] using ha1lt
      have hj2 : j ≠ a2 := by
        intro h
        apply hj
        simpa [h] using ha2lt
      have hRfix : adj3Perm n hn (liftIdxSub2 n i) j = j :=
        adj3Perm_apply_of_ne n hn (liftIdxSub2 n i) j hj0 hj1 hj2
      simpa [hRfix]
