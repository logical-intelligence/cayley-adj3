import Mathlib
import Cayley4.FixesLastTwo
import Cayley4.FixesLastTwo_iff_lastTwo
import Cayley4.adj3Perm
import Cayley4.adj3Perm_apply_of_ne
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

theorem adj3Perm_fixesLastTwo_of_lt (n : ℕ) (hn3 : 3 ≤ n) (hn5 : 5 ≤ n) (i : Fin (n - 2)) (hi : i.1 ≤ n - 5) :
  FixesLastTwo n (adj3Perm n hn3 i) := by
    classical
    have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 5) hn5
    -- reduce to checking the last two positions
    rw [FixesLastTwo_iff_lastTwo n hn2 (adj3Perm n hn3 i)]
    constructor
    · -- j = n - 2
      let j2 : Fin n := (⟨n - 2, by omega⟩ : Fin n)
      have hj0 : j2 ≠ adj3Pos0 n hn3 i := by
        intro h
        have hv := congrArg Fin.val h
        -- hv : n - 2 = i.1
        simp [j2, adj3Pos0] at hv
        omega
      have hj1 : j2 ≠ adj3Pos1 n hn3 i := by
        intro h
        have hv := congrArg Fin.val h
        simp [j2, adj3Pos1] at hv
        omega
      have hj2 : j2 ≠ adj3Pos2 n hn3 i := by
        intro h
        have hv := congrArg Fin.val h
        simp [j2, adj3Pos2] at hv
        omega
      simpa [j2] using (adj3Perm_apply_of_ne n hn3 i j2 hj0 hj1 hj2)
    · -- j = n - 1
      let j1 : Fin n := (⟨n - 1, by omega⟩ : Fin n)
      have hj0 : j1 ≠ adj3Pos0 n hn3 i := by
        intro h
        have hv := congrArg Fin.val h
        simp [j1, adj3Pos0] at hv
        omega
      have hj1 : j1 ≠ adj3Pos1 n hn3 i := by
        intro h
        have hv := congrArg Fin.val h
        simp [j1, adj3Pos1] at hv
        omega
      have hj2 : j1 ≠ adj3Pos2 n hn3 i := by
        intro h
        have hv := congrArg Fin.val h
        simp [j1, adj3Pos2] at hv
        omega
      simpa [j1] using (adj3Perm_apply_of_ne n hn3 i j1 hj0 hj1 hj2)
