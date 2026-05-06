import Mathlib
import Cayley4.Adj3Diameter
import Cayley4.Adj3Eval
import Cayley4.Adj3Length
import Cayley4.Adj3Word
import Cayley4.adj3Perm
import Cayley4.adj3Pos0
import Cayley4.adj3Pos1
import Cayley4.adj3Pos2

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

theorem Adj3Diameter_4 : Adj3Diameter 4 (by decide : 3 ≤ 4) = 4 := by
    classical
    let hn : (3 : ℕ) ≤ 4 := by decide
    -- a candidate word of length 4
    let w0 : Adj3Word 4 := [0, 1, 1, 0]
    let p0 : Equiv.Perm (Fin 4) := Adj3Eval 4 hn w0
  
    -- brute-force: every element of A4 is a product of ≤ 4 generators
    have hsurj : ∀ g : alternatingGroup (Fin 4),
        ∃ (k : Fin 5) (f : Fin k.1 → Fin 2),
          Adj3Eval 4 hn (List.ofFn f) = (g : Equiv.Perm (Fin 4)) := by
      native_decide
  
    have hdiam_le : Adj3Diameter 4 hn ≤ 4 := by
      unfold Adj3Diameter
      refine Finset.sup_le ?_
      intro g hg
      obtain ⟨k, f, hk⟩ := hsurj g
      have hmem : (k.1 : ℕ) ∈
          {m : ℕ | ∃ w : Adj3Word 4, w.length = m ∧ Adj3Eval 4 hn w = (g : Equiv.Perm (Fin 4))} := by
        refine ⟨List.ofFn f, ?_, ?_⟩
        · simpa using (List.length_ofFn f)
        · simpa using hk
      have hlen_le_k : Adj3Length 4 hn (g : Equiv.Perm (Fin 4)) ≤ k.1 := by
        unfold Adj3Length
        exact Nat.sInf_le hmem
      have hk4 : (k.1 : ℕ) ≤ 4 := by
        exact (Nat.lt_succ_iff.mp (by simpa using k.isLt))
      exact le_trans hlen_le_k hk4
  
    -- show p0 is in the alternating group, so we can use it for the diameter lower bound
    have hp0_mem : p0 ∈ alternatingGroup (Fin 4) := by
      refine (Equiv.Perm.mem_alternatingGroup).2 ?_
      native_decide
    let g0 : alternatingGroup (Fin 4) := ⟨p0, hp0_mem⟩
  
    -- compute the exact Adj3Length of p0
    have hp0_le : Adj3Length 4 hn p0 ≤ 4 := by
      have hmem4 : (4 : ℕ) ∈
          {m : ℕ | ∃ w : Adj3Word 4, w.length = m ∧ Adj3Eval 4 hn w = p0} := by
        refine ⟨w0, ?_, rfl⟩
        · decide
      unfold Adj3Length
      exact Nat.sInf_le hmem4
  
    have hp0_ge : (4 : ℕ) ≤ Adj3Length 4 hn p0 := by
      -- no representation with length < 4
      have hno : ∀ (k : Fin 4) (f : Fin k.1 → Fin 2),
          Adj3Eval 4 hn (List.ofFn f) ≠ p0 := by
        native_decide
      -- unfold and use the minimality of Nat.sInf
      unfold Adj3Length
      let S : Set ℕ := {m : ℕ | ∃ w : Adj3Word 4, w.length = m ∧ Adj3Eval 4 hn w = p0}
      have hmem4 : (4 : ℕ) ∈ S := by
        refine ⟨w0, ?_, rfl⟩
        · decide
      have hSne : S.Nonempty := ⟨4, hmem4⟩
      have hnotlt : ¬ sInf S < 4 := by
        intro hlt
        have hmin : sInf S ∈ S := Nat.sInf_mem hSne
        rcases hmin with ⟨w, hwlen, hweq⟩
        -- build a function f encoding w (since w.length = sInf S)
        let f : Fin (sInf S) → Fin 2 := fun i => w.get (Fin.cast hwlen.symm i)
        have hof : (List.ofFn f : Adj3Word 4) = w := by
          apply (List.ext_get_iff).2
          constructor
          · simpa [List.length_ofFn, hwlen]
          · intro n hn1 hn2
            -- unfold f and use get_ofFn
            -- simp can handle the necessary casts
            simpa [f] using (List.get_ofFn f ⟨n, hn1⟩)
        have : Adj3Eval 4 hn (List.ofFn f) ≠ p0 := hno ⟨sInf S, hlt⟩ f
        exact this (by simpa [hof, S] using hweq)
      exact Nat.le_of_not_lt hnotlt
  
    have hp0_eq : Adj3Length 4 hn p0 = 4 := by
      exact le_antisymm hp0_le hp0_ge
  
    have hdiam_ge : (4 : ℕ) ≤ Adj3Diameter 4 hn := by
      unfold Adj3Diameter
      refine Finset.le_sup_of_le (s := (Finset.univ : Finset (alternatingGroup (Fin 4))))
        (f := fun g => Adj3Length 4 hn (g : Equiv.Perm (Fin 4))) (b := g0) ?_ ?_
      · simp
      · -- the value at g0 is exactly 4
        have : Adj3Length 4 hn (g0 : Equiv.Perm (Fin 4)) = 4 := by
          simpa [g0] using hp0_eq
        simpa [this]
  
    have hdiam_eq : Adj3Diameter 4 hn = 4 := le_antisymm hdiam_le hdiam_ge
    simpa [hn] using hdiam_eq
