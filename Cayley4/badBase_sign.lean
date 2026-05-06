import Mathlib
import Cayley4.badBase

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

theorem badBase_sign (n : ℕ) (hn2 : 2 ≤ n) :
  Equiv.Perm.sign (badBase n hn2) = -1 := by
    classical
    haveI : NeZero n := ⟨by omega⟩
    -- enable the (scoped) `NatCast` / `AddMonoidWithOne` instance on `Fin n`
    letI : AddMonoidWithOne (Fin n) := Fin.instAddMonoidWithOne n
    let p : Fin n := (⟨n - 2, by omega⟩ : Fin n)
    let q : Fin n := (⟨n - 1, by omega⟩ : Fin n)
    have hpq : p ≠ q := by
      intro h
      have : (n - 2) = (n - 1) := by
        simpa [p, q] using congrArg Fin.val h
      omega
    let u : Equiv.Perm (Fin n) := Equiv.addRight (-(1 : Fin n))
    have h2 : (2 : Fin n) = (1 : Fin n) + (1 : Fin n) := by
      -- use the `NatCast` coming from `AddMonoidWithOne` (introduced locally above)
      have h : ((1 + 1 : ℕ) : Fin n) = (1 : Fin n) + (1 : Fin n) := by
        simpa using (Nat.cast_add (R := Fin n) 1 1)
      -- simplify the cast of `1+1`
      simpa using h
    have hneg2 : (-(2 : Fin n)) = (-(1 : Fin n)) + (-(1 : Fin n)) := by
      calc
        (-(2 : Fin n)) = -((1 : Fin n) + (1 : Fin n)) := by simpa [h2]
        _ = (-(1 : Fin n)) + (-(1 : Fin n)) := by
          simpa using (neg_add (1 : Fin n) (1 : Fin n))
    have hadd : Equiv.addRight (-(2 : Fin n)) = u * u := by
      -- `Equiv.addRight_add` has reversed order, but with a=b it is fine.
      simpa [u, hneg2] using
        (Equiv.addRight_add (a := (-(1 : Fin n))) (b := (-(1 : Fin n))))
    have hsign_add : Equiv.Perm.sign (Equiv.addRight (-(2 : Fin n))) = 1 := by
      rw [hadd, Equiv.Perm.sign_mul]
      simpa using (Int.units_mul_self (Equiv.Perm.sign u))
    simp [badBase, p, q, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hpq, hsign_add]
