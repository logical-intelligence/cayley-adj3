import Mathlib
import Cayley4.posOf
import Cayley4.tail2State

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

theorem tail2State_fst_ne_snd (n : ℕ) (hn2 : 2 ≤ n) (π : Equiv.Perm (Fin n)) : (tail2State n hn2 π).1 ≠ (tail2State n hn2 π).2 := by
    classical
    dsimp [tail2State, posOf]
    -- goal: π.symm ⟨n - 2, _⟩ ≠ π.symm ⟨n - 1, _⟩
    -- use injectivity of π.symm
    intro h
    have : (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
      -- apply π to both sides
      exact π.symm.injective h
    -- contradiction
    -- extract value equality
    have : n - 2 = n - 1 := by
      simpa using congrArg Fin.val this
    omega
