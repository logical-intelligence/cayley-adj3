import Mathlib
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

theorem adj3Pos_succ_eq (n : ℕ) (hn5 : 5 ≤ n) (hn3 : 3 ≤ n) (i : Fin (n - 3)) :
  let i0 : Fin (n - 2) := ⟨i.1, by
    have : i.1 < n - 3 := i.isLt
    omega⟩
  let i1 : Fin (n - 2) := ⟨i.1 + 1, by
    have : i.1 < n - 3 := i.isLt
    omega⟩
  adj3Pos1 n hn3 i0 = adj3Pos0 n hn3 i1 ∧
  adj3Pos2 n hn3 i0 = adj3Pos1 n hn3 i1 := by
    classical
    dsimp
    constructor
    · apply Fin.ext
      simp [adj3Pos0, adj3Pos1]
    · apply Fin.ext
      simp [adj3Pos1, adj3Pos2]
