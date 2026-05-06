import Mathlib
import Cayley4.Basic
import Cayley4.Fin_ofNat'_eq_mk_of_lt
import Cayley4.adj3Pos1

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

theorem adj3Pos1_ofNat'_eq {n : ℕ} [NeZero (n - 2)] (hn3 : 3 ≤ n) (k : ℕ) (hk : k < n - 2) :
  adj3Pos1 n hn3 (Fin.ofNat' (n - 2) k) = (⟨k + 1, by omega⟩ : Fin n) := by
    have hrepr : (Fin.ofNat' (n - 2) k) = (⟨k, hk⟩ : Fin (n - 2)) := by
      simpa using (Fin_ofNat'_eq_mk_of_lt (m := n - 2) k hk)
    apply Fin.ext
    simp [adj3Pos1, hrepr]
