import Mathlib
import Cayley4.Adj3Eval
import Cayley4.Adj3Word
import Cayley4.FixesFirstTwo
import Cayley4.FixesLastTwo
import Cayley4.GadgetG_exists
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2
import Cayley4.adjSwap
import Cayley4.badBase
import Cayley4.badBase_apply_of_ge_two
import Cayley4.badBase_apply_one
import Cayley4.badBase_apply_zero
import Cayley4.extendAdd2Hom
import Cayley4.extendAdd2Hom_fixesFirstTwo
import Cayley4.extendSub2Hom
import Cayley4.extendSub2Hom_fixesLastTwo
import Cayley4.gadgetIdx
import Cayley4.gadgetIdxVal
import Cayley4.gadgetIdx_ge_two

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

lemma _h36310_extendSub2Hom_val_of_lt (n : ℕ) (π : Equiv.Perm (Fin (n - 2))) (j : Fin n)
    (hj : (j : ℕ) < n - 2) :
    (↑((extendSub2Hom n π) j) : ℕ) = (π ⟨j.1, hj⟩).1 := by
  classical
  simp [extendSub2Hom, Equiv.Perm.ofSubtype_apply_of_mem, hj, Equiv.permCongr_apply]


lemma _h36310_extendAdd2Hom_val_of_ge_two (n : ℕ) (hn2 : 2 ≤ n) (τ : Equiv.Perm (Fin (n - 2)))
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    (extendAdd2Hom n τ j : Fin n).1 = (τ ⟨j.1 - 2, by omega⟩).1 + 2 := by
  classical
  simp [extendAdd2Hom, hn2, Equiv.Perm.ofSubtype_apply_of_mem, hj, Equiv.permCongr_apply]


theorem badBase_extendAdd2Hom_mul_gadget (n : ℕ) (hn5 : 5 ≤ n) (s : Fin (n - 3)) (τ : Equiv.Perm (Fin (n - 2))) :
  ∃ g : Adj3Word n,
    g.length = n ∧
    (badBase n (by omega) * extendAdd2Hom n τ) * Adj3Eval n (by omega) g =
      extendSub2Hom n (τ * adjSwap (n - 2) (by omega)
        (⟨s.1, by
          have : s.1 < n - 3 := s.2
          omega⟩ : Fin ((n - 2) - 1))) := by
    classical
    rcases GadgetG_exists n hn5 s with ⟨g, hlen, hact, hnm2, hnm1⟩
    refine ⟨g, hlen, ?_⟩
    let t : Fin ((n - 2) - 1) :=
      (⟨s.1, by
        have : s.1 < n - 3 := s.2
        omega⟩ : Fin ((n - 2) - 1))
    let π : Equiv.Perm (Fin (n - 2)) := τ * adjSwap (n - 2) (by omega) t
    -- rewrite the goal to use `π`
    change (badBase n (by omega) * extendAdd2Hom n τ) * Adj3Eval n (by omega) g = extendSub2Hom n π
    ext j
    by_cases hj : (j : ℕ) < n - 2
    ·
      have hn2 : 2 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      have hρ : Adj3Eval n (by omega) g j = gadgetIdx n hn5 s j hj := hact j hj
      have hx2 : 2 ≤ (gadgetIdx n hn5 s j hj : Fin n).1 := gadgetIdx_ge_two n hn5 s j hj
      -- compute value of `extendAdd2Hom` on `gadgetIdx ...`
      have hEA : (extendAdd2Hom n τ (gadgetIdx n hn5 s j hj) : Fin n).1 =
          (τ ⟨(gadgetIdx n hn5 s j hj : Fin n).1 - 2, by omega⟩).1 + 2 := by
        simpa using
          _h36310_extendAdd2Hom_val_of_ge_two n hn2 τ (gadgetIdx n hn5 s j hj) hx2
      have hx2' : 2 ≤ (extendAdd2Hom n τ (gadgetIdx n hn5 s j hj) : Fin n).1 := by
        have : 2 ≤ (τ ⟨(gadgetIdx n hn5 s j hj : Fin n).1 - 2, by omega⟩).1 + 2 := by omega
        simpa [hEA] using this
      have hBB : (badBase n (by omega) (extendAdd2Hom n τ (gadgetIdx n hn5 s j hj)) : Fin n).1 =
          (extendAdd2Hom n τ (gadgetIdx n hn5 s j hj) : Fin n).1 - 2 := by
        simpa using
          badBase_apply_of_ge_two n hn3 (extendAdd2Hom n τ (gadgetIdx n hn5 s j hj)) hx2'
      -- LHS value as Nat
      have hLHS : (↑(((badBase n (by omega) * extendAdd2Hom n τ) * Adj3Eval n (by omega) g) j) : ℕ) =
          (τ ⟨(gadgetIdx n hn5 s j hj : Fin n).1 - 2, by omega⟩).1 := by
        simp [Equiv.Perm.mul_apply, hρ]
        rw [hBB]
        rw [hEA]
        simp [Nat.add_sub_cancel]
      -- RHS value as Nat
      have hRHS : (↑((extendSub2Hom n π) j) : ℕ) = (π ⟨j.1, hj⟩).1 := by
        simpa using _h36310_extendSub2Hom_val_of_lt n π j hj
      -- identify the preimage index
      have hswap : (⟨(gadgetIdx n hn5 s j hj : Fin n).1 - 2, by omega⟩ : Fin (n - 2)) =
          (adjSwap (n - 2) (by omega) t) ⟨j.1, hj⟩ := by
        classical
        apply Fin.ext
        let j0 : Fin (n - 2) := ⟨j.1, hj⟩
        -- the two swapped points
        let a : Fin (n - 2) := ⟨t.1, lt_trans t.isLt (by omega)⟩
        let b : Fin (n - 2) := by
          refine ⟨t.1 + 1, ?_⟩
          have ht : t.1 < (n - 2) - 1 := t.isLt
          omega
        by_cases hjs : j.1 = s.1
        ·
          have hj0a : j0 = a := by
            apply Fin.ext
            simpa [j0, a, t] using hjs
          have hxval : (gadgetIdx n hn5 s j hj : Fin n).1 - 2 = s.1 + 1 := by
            simp [gadgetIdx, gadgetIdxVal, hjs]
          have hswapval : ((adjSwap (n - 2) (by omega) t) j0 : Fin (n - 2)).1 = s.1 + 1 := by
            simp [adjSwap, t, j0, a, b, hj0a]
          exact hxval.trans hswapval.symm
        ·
          by_cases hjs1 : j.1 = s.1 + 1
          ·
            have hj0b : j0 = b := by
              apply Fin.ext
              simpa [j0, b, t] using hjs1
            have hxval : (gadgetIdx n hn5 s j hj : Fin n).1 - 2 = s.1 := by
              simp [gadgetIdx, gadgetIdxVal, hjs, hjs1]
            have hswapval : ((adjSwap (n - 2) (by omega) t) j0 : Fin (n - 2)).1 = s.1 := by
              simp [adjSwap, t, j0, a, b, hj0b]
            exact hxval.trans hswapval.symm
          ·
            have hj0ne_a : j0 ≠ a := by
              intro h
              have : j.1 = s.1 := by
                simpa [j0, a, t] using congrArg (fun z : Fin (n - 2) => (z : ℕ)) h
              exact hjs this
            have hj0ne_b : j0 ≠ b := by
              intro h
              have : j.1 = s.1 + 1 := by
                simpa [j0, b, t] using congrArg (fun z : Fin (n - 2) => (z : ℕ)) h
              exact hjs1 this
            have hxval : (gadgetIdx n hn5 s j hj : Fin n).1 - 2 = j.1 := by
              simp [gadgetIdx, gadgetIdxVal, hjs, hjs1]
            have hswapval : ((adjSwap (n - 2) (by omega) t) j0 : Fin (n - 2)).1 = j.1 := by
              simp [adjSwap, t, j0, a, b, Equiv.swap_apply_of_ne_of_ne hj0ne_a hj0ne_b]
            exact hxval.trans hswapval.symm
      have hπ : (π ⟨j.1, hj⟩).1 = (τ ((adjSwap (n - 2) (by omega) t) ⟨j.1, hj⟩)).1 := by
        simp [π, Equiv.Perm.mul_apply]
      have hmid : (τ ⟨(gadgetIdx n hn5 s j hj : Fin n).1 - 2, by omega⟩).1 = (π ⟨j.1, hj⟩).1 := by
        have : (τ ⟨(gadgetIdx n hn5 s j hj : Fin n).1 - 2, by omega⟩).1 =
            (τ ((adjSwap (n - 2) (by omega) t) ⟨j.1, hj⟩)).1 := by
          simpa [hswap]
        exact this.trans hπ.symm
      exact hLHS.trans (hmid.trans hRHS.symm)
    ·
      have hfixR : FixesLastTwo n (extendSub2Hom n π) := extendSub2Hom_fixesLastTwo n π
      have hff : FixesFirstTwo n (extendAdd2Hom n τ) := extendAdd2Hom_fixesFirstTwo n τ
      have hjcases : (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 := by
        have : n - 2 ≤ (j : ℕ) := Nat.le_of_not_gt hj
        omega
      cases hjcases with
      | inl hjm2 =>
          have hjEq : j = (⟨n - 2, by omega⟩ : Fin n) := by
            apply Fin.ext
            simpa using hjm2
          have h1lt : ((⟨1, by omega⟩ : Fin n) : ℕ) < 2 := by
            simpa using (show (1 : ℕ) < 2 from by decide)
          have hfix1 : extendAdd2Hom n τ (⟨1, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := by
            simpa using hff (⟨1, by omega⟩ : Fin n) h1lt
          have hR : (extendSub2Hom n π) (⟨n - 2, by omega⟩ : Fin n) = (⟨n - 2, by omega⟩ : Fin n) := by
            simpa using hfixR (⟨n - 2, by omega⟩ : Fin n) (by omega)
          simpa [hjEq, Equiv.Perm.mul_apply, hnm2, hfix1, badBase_apply_one, hR]
      | inr hjm1 =>
          have hjEq : j = (⟨n - 1, by omega⟩ : Fin n) := by
            apply Fin.ext
            simpa using hjm1
          have h0lt : ((⟨0, by omega⟩ : Fin n) : ℕ) < 2 := by
            simpa using (show (0 : ℕ) < 2 from by decide)
          have hfix0 : extendAdd2Hom n τ (⟨0, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
            simpa using hff (⟨0, by omega⟩ : Fin n) h0lt
          have hR : (extendSub2Hom n π) (⟨n - 1, by omega⟩ : Fin n) = (⟨n - 1, by omega⟩ : Fin n) := by
            simpa using hfixR (⟨n - 1, by omega⟩ : Fin n) (by omega)
          simpa [hjEq, Equiv.Perm.mul_apply, hnm1, hfix0, badBase_apply_zero, hR]
  
