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

theorem div2_le_of_le_two_mul_add_one {m k : ℕ} (h : m ≤ 2 * k + 1) : m / 2 ≤ k := by
    classical
    by_contra hk
    have hklt : k < m / 2 := lt_of_not_ge hk
    have hk' : k + 1 ≤ m / 2 := Nat.succ_le_of_lt hklt
    have hgc := Nat.galoisConnection_mul_div (k := 2) (by decide : 0 < (2 : ℕ))
    have hmul : (k + 1) * 2 ≤ m := (hgc (k + 1) m).2 hk'
    have hle : (k + 1) * 2 ≤ 2 * k + 1 := le_trans hmul h
    -- now `hle` is impossible: (k+1)*2 = 2*k+2 > 2*k+1
    omega
