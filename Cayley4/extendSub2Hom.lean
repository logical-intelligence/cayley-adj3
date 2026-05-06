import Mathlib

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

noncomputable def extendSub2Hom (n : ℕ) : Equiv.Perm (Fin (n - 2)) →* Equiv.Perm (Fin n) := by
  classical
  let f : Fin (n - 2) ≃ { j : Fin n // (j : ℕ) < n - 2 } :=
    Fin.castLEquiv (Nat.sub_le n 2)
  exact (Equiv.Perm.ofSubtype : Equiv.Perm { j : Fin n // (j : ℕ) < n - 2 } →* Equiv.Perm (Fin n)).comp
    (f.permCongrHom.toMonoidHom)
