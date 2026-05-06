import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Eval_append
import Cayley4.Adj3Word
import Cayley4.D
import Cayley4.D'
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.adjSwap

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

theorem SortPair_exists_base4 (hn3 : 3 ≤ 4) :
  ( (∀ π : alternatingGroup (Fin 4),
      ∃ w : Adj3Word 4,
        (π : Equiv.Perm (Fin 4)) * Adj3Eval 4 hn3 w = 1 ∧
        w.length ≤ D 4)
    ∧
    (∀ τ : Equiv.Perm (Fin 4), τ ∉ alternatingGroup (Fin 4) →
      ∃ α β : Adj3Word 4, ∃ s : Fin (4 - 1),
        τ * Adj3Eval 4 hn3 α * adjSwap 4 (by decide : 2 ≤ 4) s * Adj3Eval 4 hn3 β = 1 ∧
        α.length + β.length ≤ D' 4) ) := by
    -- replace the irrelevant proof `hn3` by a closed canonical proof so `native_decide` can evaluate
    have hhn3 : hn3 = (by decide : 3 ≤ 4) := Subsingleton.elim _ _
    subst hhn3
    constructor
    · intro π
      have hAll :
          ∀ π : alternatingGroup (Fin 4),
            ∃ k : Fin (D 4 + 1),
              ∃ f : Fin k.1 → Fin (4 - 2),
                (π : Equiv.Perm (Fin 4)) * Adj3Eval 4 (by decide : 3 ≤ 4) (List.ofFn f) = 1 := by
        native_decide
      rcases hAll π with ⟨k, f, hk⟩
      refine ⟨List.ofFn f, ?_, ?_⟩
      · simpa using hk
      ·
        have hk' : k.1 ≤ D 4 := Nat.lt_succ_iff.mp k.isLt
        simpa using hk'
    · intro τ hτ
      -- from `hτ` we can extract `sign τ = -1`, since for permutations sign is ±1
      have hsign_ne_one : Equiv.Perm.sign τ ≠ (1 : ℤˣ) := by
        intro hs
        apply hτ
        exact (Equiv.Perm.mem_alternatingGroup (α := Fin 4) (f := τ)).2 hs
      have hsign : Equiv.Perm.sign τ = (-1 : ℤˣ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
        · exfalso
          exact hsign_ne_one hs
        · simpa using hs
      have hAll :
          ∀ τ : Equiv.Perm (Fin 4),
            Equiv.Perm.sign τ = (-1 : ℤˣ) →
              ∃ kα : Fin (D' 4 + 1),
                ∃ fα : Fin kα.1 → Fin (4 - 2),
                  ∃ kβ : Fin (D' 4 + 1),
                    ∃ fβ : Fin kβ.1 → Fin (4 - 2),
                      ∃ s : Fin (4 - 1),
                        τ * Adj3Eval 4 (by decide : 3 ≤ 4) (List.ofFn fα) *
                            adjSwap 4 (by decide : 2 ≤ 4) s *
                            Adj3Eval 4 (by decide : 3 ≤ 4) (List.ofFn fβ) = 1 ∧
                          kα.1 + kβ.1 ≤ D' 4 := by
        native_decide
      rcases hAll τ hsign with ⟨kα, fα, kβ, fβ, s, hEq, hlen⟩
      refine ⟨List.ofFn fα, List.ofFn fβ, s, ?_, ?_⟩
      · simpa using hEq
      ·
        -- `simp` turns `List.length (List.ofFn f)` into the corresponding `k.1`
        simpa using hlen
