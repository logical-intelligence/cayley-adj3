import Mathlib
import Cayley4.ceilHalf
import Cayley4.leftInvCount
import Cayley4.potential
import Cayley4.potential_revPerm
import Cayley4.potential_revPerm_mul_swap12
import Cayley4.swap12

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

theorem exists_alt_potential_eq_floor (n : ℕ) (hn : 3 ≤ n) :
  ∃ w : alternatingGroup (Fin n), potential n (w : Equiv.Perm (Fin n)) = n^2 / 4 := by
    classical
    let r : Equiv.Perm (Fin n) := (Fin.revPerm : Equiv.Perm (Fin n))
    let s : Equiv.Perm (Fin n) := swap12 n hn
    have hrpot : potential n r = n ^ 2 / 4 := by
      simpa [r] using (potential_revPerm (n := n))
    have hspot : potential n (r * s) = n ^ 2 / 4 := by
      simpa [r, s] using (potential_revPerm_mul_swap12 (n := n) hn)
    by_cases hsign : Equiv.Perm.sign r = (1 : ℤˣ)
    · refine ⟨⟨r, ?_⟩, hrpot⟩
      -- membership in alternating group is sign = 1
      simpa [alternatingGroup, Equiv.Perm.mem_alternatingGroup, hsign]
    · -- then r is odd, so r*s is even since s is a swap
      have hs : Equiv.Perm.sign s = (-1 : ℤˣ) := by
        classical
        have h1 : (1 : ℕ) < n := lt_of_lt_of_le (by decide : (1 : ℕ) < 3) hn
        have h2 : (2 : ℕ) < n := lt_of_lt_of_le (by decide : (2 : ℕ) < 3) hn
        let a : Fin n := ⟨1, h1⟩
        let b : Fin n := ⟨2, h2⟩
        have hab : a ≠ b := by
          intro h
          have : (1 : ℕ) = 2 := by simpa [a, b] using congrArg Fin.val h
          exact (by decide : (1 : ℕ) ≠ 2) this
        -- unfold s to the swap
        simp [s, swap12, a, b, Equiv.Perm.sign_swap, hab]
      have hr : Equiv.Perm.sign r = (-1 : ℤˣ) := by
        have hor : Equiv.Perm.sign r = (1 : ℤˣ) ∨ Equiv.Perm.sign r = (-1 : ℤˣ) := by
          simpa using (Int.units_eq_one_or (Equiv.Perm.sign r))
        cases hor with
        | inl h => exact (False.elim (hsign h))
        | inr h => exact h
      refine ⟨⟨r * s, ?_⟩, hspot⟩
      have : Equiv.Perm.sign (r * s) = (1 : ℤˣ) := by
        simp [Equiv.Perm.sign_mul, hr, hs]
      simpa [alternatingGroup, Equiv.Perm.mem_alternatingGroup, this]
