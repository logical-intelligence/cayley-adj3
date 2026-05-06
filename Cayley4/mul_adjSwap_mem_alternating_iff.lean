import Mathlib
import Cayley4.adjSwap
import Cayley4.adjSwap_sign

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

theorem mul_adjSwap_mem_alternating_iff (n : ℕ) (hn2 : 2 ≤ n) (τ : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
  (τ * adjSwap n hn2 s ∈ alternatingGroup (Fin n)) ↔ (τ ∉ alternatingGroup (Fin n)) := by
    classical
    have hmul : Equiv.Perm.sign (τ * adjSwap n hn2 s) =
        Equiv.Perm.sign τ * (-1 : ℤˣ) := by
      simpa [Equiv.Perm.sign_mul, adjSwap_sign] using
        (Equiv.Perm.sign_mul τ (adjSwap n hn2 s))
    constructor
    · intro hmem
      have hsign1 : Equiv.Perm.sign (τ * adjSwap n hn2 s) = 1 :=
        (Equiv.Perm.mem_alternatingGroup (f := τ * adjSwap n hn2 s)).1 hmem
      have hsign2 : Equiv.Perm.sign τ * (-1 : ℤˣ) = 1 := by
        simpa [hmul] using hsign1
      -- show τ ∉ alternatingGroup
      intro hτ
      have hsignτ : Equiv.Perm.sign τ = 1 :=
        (Equiv.Perm.mem_alternatingGroup (f := τ)).1 hτ
      have hneg : (-1 : ℤˣ) = (1 : ℤˣ) := by
        simpa [hsignτ] using hsign2
      have hne : (-1 : ℤˣ) ≠ (1 : ℤˣ) := by decide
      exact hne hneg
    · intro hnot
      have hsignτne : Equiv.Perm.sign τ ≠ 1 := by
        intro hsignτ
        apply hnot
        exact (Equiv.Perm.mem_alternatingGroup (f := τ)).2 hsignτ
      have hsignτ : Equiv.Perm.sign τ = (-1 : ℤˣ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hneg
        · exfalso
          exact hsignτne h1
        · simpa using hneg
      have hsignProd : Equiv.Perm.sign (τ * adjSwap n hn2 s) = 1 := by
        calc
          Equiv.Perm.sign (τ * adjSwap n hn2 s)
              = Equiv.Perm.sign τ * Equiv.Perm.sign (adjSwap n hn2 s) :=
                Equiv.Perm.sign_mul τ (adjSwap n hn2 s)
          _ = (-1 : ℤˣ) * (-1 : ℤˣ) := by
                simp [hsignτ, adjSwap_sign]
          _ = 1 := by simp
      exact (Equiv.Perm.mem_alternatingGroup (f := τ * adjSwap n hn2 s)).2 hsignProd
