import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
import Cayley4.adj3Perm_apply_pos0
import Cayley4.adj3Perm_apply_pos1
import Cayley4.adj3Perm_apply_pos2
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2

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

theorem adj3Perm_gadget4 (n : ℕ) (hn : 3 ≤ n) (hn5 : 5 ≤ n) (i : Fin (n - 3)) :
  let i0 : Fin (n - 2) := ⟨i.1, by
    have : i.1 < n - 3 := i.isLt
    omega⟩
  let i1 : Fin (n - 2) := ⟨i.1 + 1, by
    have : i.1 < n - 3 := i.isLt
    omega⟩
  let p0 : Fin n := adj3Pos0 n hn i0
  let p1 : Fin n := adj3Pos1 n hn i0
  let p2 : Fin n := adj3Pos2 n hn i0
  let p3 : Fin n := adj3Pos2 n hn i1
  Adj3Eval n hn [i0, i1] = Equiv.swap p0 p1 * Equiv.swap p2 p3 := by
    classical
    -- unfold the `let`-bindings from the statement
    dsimp
  
    -- name the indices and positions
    set i0 : Fin (n - 2) := ⟨i.1, by
      have : i.1 < n - 3 := i.isLt
      omega⟩ with hi0
    set i1 : Fin (n - 2) := ⟨i.1 + 1, by
      have : i.1 < n - 3 := i.isLt
      omega⟩ with hi1
    set p0 : Fin n := adj3Pos0 n hn i0 with hp0
    set p1 : Fin n := adj3Pos1 n hn i0 with hp1
    set p2 : Fin n := adj3Pos2 n hn i0 with hp2
    set p3 : Fin n := adj3Pos2 n hn i1 with hp3
  
    -- relate the three positions for `i1` to `p1,p2,p3`
    have hq0 : adj3Pos0 n hn i1 = p1 := by
      ext
      simp [adj3Pos0, adj3Pos1, hi1, hp1, hi0]
    have hq1 : adj3Pos1 n hn i1 = p2 := by
      ext
      simp [adj3Pos1, adj3Pos2, hi1, hp2, hi0]
    have hq2 : adj3Pos2 n hn i1 = p3 := by
      ext
      simp [adj3Pos2, hi1, hp3]
  
    -- distinctness of the four positions
    have hp01 : p0 ≠ p1 := by
      intro h
      have hv : (p0 : ℕ) = (p1 : ℕ) := congrArg Fin.val h
      have hv' : (i.1 : ℕ) = i.1 + 1 := by
        simpa [adj3Pos0, adj3Pos1, hp0, hp1, hi0] using hv
      have hlt : (i.1 : ℕ) < i.1 + 1 := Nat.lt_succ_self _
      exact (Nat.ne_of_lt hlt) hv'
    have hp02 : p0 ≠ p2 := by
      intro h
      have hv : (p0 : ℕ) = (p2 : ℕ) := congrArg Fin.val h
      have hv' : (i.1 : ℕ) = i.1 + 2 := by
        simpa [adj3Pos0, adj3Pos2, hp0, hp2, hi0] using hv
      have hlt : (i.1 : ℕ) < i.1 + 2 := by omega
      exact (Nat.ne_of_lt hlt) hv'
    have hp12 : p1 ≠ p2 := by
      intro h
      have hv : (p1 : ℕ) = (p2 : ℕ) := congrArg Fin.val h
      have hv' : (i.1 : ℕ) + 1 = i.1 + 2 := by
        simpa [adj3Pos1, adj3Pos2, hp1, hp2, hi0] using hv
      have hlt : (i.1 : ℕ) + 1 < i.1 + 2 := by omega
      exact (Nat.ne_of_lt hlt) hv'
    have hp03 : p0 ≠ p3 := by
      intro h
      have hv : (p0 : ℕ) = (p3 : ℕ) := congrArg Fin.val h
      have hv' : (i.1 : ℕ) = i.1 + 1 + 2 := by
        simpa [adj3Pos0, adj3Pos2, hp0, hp3, hi0, hi1] using hv
      have hlt : (i.1 : ℕ) < i.1 + 1 + 2 := by omega
      exact (Nat.ne_of_lt hlt) hv'
    have hp13 : p1 ≠ p3 := by
      intro h
      have hv : (p1 : ℕ) = (p3 : ℕ) := congrArg Fin.val h
      have hv' : (i.1 : ℕ) + 1 = i.1 + 1 + 2 := by
        simpa [adj3Pos1, adj3Pos2, hp1, hp3, hi0, hi1] using hv
      have hlt : (i.1 : ℕ) + 1 < i.1 + 1 + 2 := by omega
      exact (Nat.ne_of_lt hlt) hv'
    have hp23 : p2 ≠ p3 := by
      intro h
      have hv : (p2 : ℕ) = (p3 : ℕ) := congrArg Fin.val h
      have hv' : (i.1 : ℕ) + 2 = i.1 + 1 + 2 := by
        simpa [adj3Pos2, hp2, hp3, hi0, hi1] using hv
      have hlt : (i.1 : ℕ) + 2 < i.1 + 1 + 2 := by omega
      exact (Nat.ne_of_lt hlt) hv'
  
    -- prove equality of permutations by pointwise equality
    ext x
    -- expand evaluation and multiplication
    simp [Adj3Eval, Equiv.Perm.mul_apply]
  
    by_cases hx0 : x = p0
    · subst hx0
      have hfix1 : adj3Perm n hn i1 p0 = p0 := by
        apply adj3Perm_apply_of_ne n hn i1 p0
        · simpa [hq0] using hp01
        · simpa [hq1] using hp02
        · simpa [hq2] using hp03
      have hstep0 : adj3Perm n hn i0 p0 = p1 := by
        simpa [hp0, hp1] using (adj3Perm_apply_pos0 n hn i0)
      simp [hfix1, hstep0, Equiv.swap_apply_def, hp02, hp03]
  
    · by_cases hx1 : x = p1
      · subst hx1
        have hstep1 : adj3Perm n hn i1 p1 = p2 := by
          simpa [hq0, hq1] using (adj3Perm_apply_pos0 n hn i1)
        have hstep0 : adj3Perm n hn i0 p2 = p0 := by
          simpa [hp2, hp0] using (adj3Perm_apply_pos2 n hn i0)
        simp [hstep1, hstep0, Equiv.swap_apply_def, hp12, hp13]
  
      · by_cases hx2 : x = p2
        · subst hx2
          have hstep1 : adj3Perm n hn i1 p2 = p3 := by
            simpa [hq1, hq2] using (adj3Perm_apply_pos1 n hn i1)
          have hfix0 : adj3Perm n hn i0 p3 = p3 := by
            apply adj3Perm_apply_of_ne n hn i0 p3
            · simpa [hp0] using hp03.symm
            · simpa [hp1] using hp13.symm
            · simpa [hp2] using hp23.symm
          simp [hstep1, hfix0, Equiv.swap_apply_def, hp03.symm, hp13.symm]
  
        · by_cases hx3 : x = p3
          · subst hx3
            have hstep1 : adj3Perm n hn i1 p3 = p1 := by
              simpa [hq2, hq0] using (adj3Perm_apply_pos2 n hn i1)
            have hstep0 : adj3Perm n hn i0 p1 = p2 := by
              simpa [hp1, hp2] using (adj3Perm_apply_pos1 n hn i0)
            simp [hstep1, hstep0, Equiv.swap_apply_def, hp02.symm, hp12.symm]
  
          · -- outside the window: both sides fix `x`
            have hfix1 : adj3Perm n hn i1 x = x := by
              apply adj3Perm_apply_of_ne n hn i1 x
              · simpa [hq0] using hx1
              · simpa [hq1] using hx2
              · simpa [hq2] using hx3
            have hfix0 : adj3Perm n hn i0 x = x := by
              apply adj3Perm_apply_of_ne n hn i0 x
              · simpa [hp0] using hx0
              · simpa [hp1] using hx1
              · simpa [hp2] using hx2
            simp [hfix1, hfix0, Equiv.swap_apply_def, hx0, hx1, hx2, hx3]
