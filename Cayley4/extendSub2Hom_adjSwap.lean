import Mathlib
import Cayley4.adjSwap
import Cayley4.extendSub2Hom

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

theorem extendSub2Hom_adjSwap (n : ℕ) (hn5 : 5 ≤ n) (s : Fin ((n - 2) - 1)) :
  extendSub2Hom n (adjSwap (n - 2) (by omega) s) =
    adjSwap n (by omega) (⟨s.1, by omega⟩ : Fin (n - 1)) := by
    classical
    -- choose canonical points in `Fin n` that should be swapped
    let i0 : Fin n := ⟨s.1, by omega⟩
    let i1 : Fin n := ⟨s.1 + 1, by omega⟩
  
    have hrhs : adjSwap n (by omega) (⟨s.1, by omega⟩ : Fin (n - 1)) = Equiv.swap i0 i1 := by
      -- `adjSwap` is a swap; the only issue is proof-irrelevance of the bounds proofs
      simp [adjSwap, i0, i1]
  
    have hlhs : extendSub2Hom n (adjSwap (n - 2) (by omega) s) = Equiv.swap i0 i1 := by
      -- reduce `extendSub2Hom` to `ofSubtype` applied to a conjugated swap
      let e : Fin (n - 2) ≃ { j : Fin n // (j : ℕ) < n - 2 } :=
        Fin.castLEquiv (Nat.sub_le n 2)
      let a0 : Fin (n - 2) := ⟨s.1, by omega⟩
      let a1 : Fin (n - 2) := ⟨s.1 + 1, by omega⟩
  
      have hperm : e.permCongr (Equiv.swap a0 a1) = Equiv.swap (e a0) (e a1) := by
        ext x
        by_cases hx0 : x = e a0
        · subst hx0
          simp [Equiv.permCongr_apply]
        · by_cases hx1 : x = e a1
          · subst hx1
            simp [Equiv.permCongr_apply]
          · have hne0 : e.symm x ≠ a0 := by
              intro h
              apply hx0
              have := congrArg e h
              simpa using this
            have hne1 : e.symm x ≠ a1 := by
              intro h
              apply hx1
              have := congrArg e h
              simpa using this
            simp [Equiv.permCongr_apply, Equiv.swap_apply_of_ne_of_ne, hx0, hx1, hne0, hne1]
  
      -- unfold everything and use `ofSubtype_swap_eq`
      simp [extendSub2Hom, adjSwap, e, a0, a1, hperm, Equiv.Perm.ofSubtype_swap_eq, i0, i1]
  
    -- finish by comparing both sides to the same canonical swap
    exact hlhs.trans hrhs.symm
