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

theorem SortPair_exists_base3 (hn3 : 3 ≤ 3) :
  ( (∀ π : alternatingGroup (Fin 3),
      ∃ w : Adj3Word 3,
        (π : Equiv.Perm (Fin 3)) * Adj3Eval 3 hn3 w = 1 ∧
        w.length ≤ D 3)
    ∧
    (∀ τ : Equiv.Perm (Fin 3), τ ∉ alternatingGroup (Fin 3) →
      ∃ α β : Adj3Word 3, ∃ s : Fin (3 - 1),
        τ * Adj3Eval 3 hn3 α * adjSwap 3 (by decide : 2 ≤ 3) s * Adj3Eval 3 hn3 β = 1 ∧
        α.length + β.length ≤ D' 3) ) := by
    -- For `native_decide` we use a fixed proof of `3 ≤ 3`, and then transport to the
    -- given proof `hn3` by proof irrelevance.
    have hhn3 : (by decide : 3 ≤ 3) = hn3 := Subsingleton.elim _ _
  
    -- Even part: brute-force among the three words of lengths 0,1,2.
    have hEven : ∀ π : alternatingGroup (Fin 3),
        ∃ k : Fin 3,
          (π : Equiv.Perm (Fin 3)) *
              Adj3Eval 3 (by decide : 3 ≤ 3)
                ((fun k : Fin 3 =>
                    match k with
                    | ⟨0, _⟩ => ([] : Adj3Word 3)
                    | ⟨1, _⟩ => [⟨0, by decide⟩]
                    | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨0, by decide⟩])
                  k) =
            1 := by
      native_decide
  
    -- A complete case split of `S₃`.
    have hcasesRaw : ∀ τ : Equiv.Perm (Fin 3),
        τ = 1 ∨
          τ = Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩ ∨
          τ = Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩ ∨
          τ = Equiv.swap (⟨1, by decide⟩ : Fin 3) ⟨2, by decide⟩ ∨
          τ = (Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩) *
                (Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩) ∨
          τ = ((Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩) *
                (Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩)) *
                ((Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩) *
                  (Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩) ) := by
      native_decide
  
    -- Name the relevant permutations.
    let a0 : Fin 3 := ⟨0, by decide⟩
    let a1 : Fin 3 := ⟨1, by decide⟩
    let a2 : Fin 3 := ⟨2, by decide⟩
    let σ01 : Equiv.Perm (Fin 3) := Equiv.swap a0 a1
    let σ02 : Equiv.Perm (Fin 3) := Equiv.swap a0 a2
    let σ12 : Equiv.Perm (Fin 3) := Equiv.swap a1 a2
    let c012 : Equiv.Perm (Fin 3) := σ02 * σ01
    let c021 : Equiv.Perm (Fin 3) := c012 * c012
  
    have hcases : ∀ τ : Equiv.Perm (Fin 3),
        τ = 1 ∨ τ = σ01 ∨ τ = σ02 ∨ τ = σ12 ∨ τ = c012 ∨ τ = c021 := by
      intro τ
      simpa [σ01, σ02, σ12, c012, c021] using hcasesRaw τ
  
    refine ⟨?_, ?_⟩
    · intro π
      rcases hEven π with ⟨k, hk⟩
      refine ⟨
        (fun k : Fin 3 =>
            match k with
            | ⟨0, _⟩ => ([] : Adj3Word 3)
            | ⟨1, _⟩ => [⟨0, by decide⟩]
            | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨0, by decide⟩])
          k,
        ?_,
        ?_⟩
      · -- equation: transport from the `by decide` version
        have hk' :
            (π : Equiv.Perm (Fin 3)) *
                Adj3Eval 3 (by decide : 3 ≤ 3)
                  ((fun k : Fin 3 =>
                      match k with
                      | ⟨0, _⟩ => ([] : Adj3Word 3)
                      | ⟨1, _⟩ => [⟨0, by decide⟩]
                      | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨0, by decide⟩])
                    k) =
              1 := hk
        simpa [hhn3] using hk'
      · -- length bound
        fin_cases k <;> simp [D]
  
    · intro τ hτ
      have hτcases := hcases τ
      rcases hτcases with h1 | h2
      · -- τ = 1 is impossible
        subst h1
        exact (hτ (by simpa using (alternatingGroup (Fin 3)).one_mem)).elim
      · rcases h2 with h01 | hrest
        · -- τ = σ01
          subst h01
          let s0 : Fin (3 - 1) := ⟨0, by decide⟩
          refine ⟨[], [], s0, ?_, ?_⟩
          · have hs :
              σ01 * Adj3Eval 3 (by decide : 3 ≤ 3) [] *
                  adjSwap 3 (by decide : 2 ≤ 3) s0 *
                Adj3Eval 3 (by decide : 3 ≤ 3) [] = 1 := by
              native_decide
            simpa [hhn3] using hs
          · simp [D', D]
        · rcases hrest with h02 | hrest
          · -- τ = σ02
            subst h02
            let s0 : Fin (3 - 1) := ⟨0, by decide⟩
            let i0 : Fin (3 - 2) := ⟨0, by decide⟩
            refine ⟨[i0], [], s0, ?_, ?_⟩
            · have hs :
                σ02 * Adj3Eval 3 (by decide : 3 ≤ 3) [i0] *
                    adjSwap 3 (by decide : 2 ≤ 3) s0 *
                  Adj3Eval 3 (by decide : 3 ≤ 3) [] = 1 := by
                native_decide
              simpa [hhn3] using hs
            · simp [D', D]
          · rcases hrest with h12 | hrest
            · -- τ = σ12
              subst h12
              let s1 : Fin (3 - 1) := ⟨1, by decide⟩
              refine ⟨[], [], s1, ?_, ?_⟩
              · have hs :
                  σ12 * Adj3Eval 3 (by decide : 3 ≤ 3) [] *
                      adjSwap 3 (by decide : 2 ≤ 3) s1 *
                    Adj3Eval 3 (by decide : 3 ≤ 3) [] = 1 := by
                  native_decide
                simpa [hhn3] using hs
              · simp [D', D]
            · rcases hrest with hc012 | hc021
              · -- τ = c012 (even), contradiction
                subst hc012
                have hsign : Equiv.Perm.sign c012 = 1 := by
                  native_decide
                have hc : c012 ∈ alternatingGroup (Fin 3) := by
                  simpa [Equiv.Perm.mem_alternatingGroup] using hsign
                exact (hτ hc).elim
              · -- τ = c021 (even), contradiction
                subst hc021
                have hsign : Equiv.Perm.sign c021 = 1 := by
                  native_decide
                have hc : c021 ∈ alternatingGroup (Fin 3) := by
                  simpa [Equiv.Perm.mem_alternatingGroup] using hsign
                exact (hτ hc).elim
