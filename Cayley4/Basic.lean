import Mathlib

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.setOption false

-- Compatibility shim for deprecated Fin.ofNat'
namespace Fin

def ofNat' (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩

theorem val_ofNat' {n : ℕ} [NeZero n] (k : ℕ) : (Fin.ofNat' n k).val = k % n := rfl

end Fin
