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

theorem Adj3Diameter_3 : Adj3Diameter 3 (by decide : 3 ≤ 3) = 2 := by
    classical
    let hn : (3:ℕ) ≤ 3 := by decide
    have hmain : Adj3Diameter 3 hn = 2 := by
      -- helper specialized to our word type
      have word_eq_nil_of_length_eq_zero (w : Adj3Word 3) (hw : w.length = 0) : w = [] := by
        cases w with
        | nil => rfl
        | cons a t =>
            exfalso
            have : Nat.succ t.length = 0 := by simpa using hw
            exact (Nat.succ_ne_zero _ this)
  
      let σ : Equiv.Perm (Fin 3) := adj3Perm 3 hn (0 : Fin (3 - 2))
      have hσ : σ = Equiv.swap (0 : Fin 3) (2 : Fin 3) * Equiv.swap (0 : Fin 3) (1 : Fin 3) := by
        simp [σ, adj3Perm, adj3Pos0, adj3Pos1, adj3Pos2, hn]
      have hsign : Equiv.Perm.sign σ = 1 := by
        simp [hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, show (0 : Fin 3) ≠ 2 by decide,
          show (0 : Fin 3) ≠ 1 by decide]
      have hσalt : σ ∈ alternatingGroup (Fin 3) := by
        simpa [Equiv.Perm.mem_alternatingGroup] using hsign
      let σA : alternatingGroup (Fin 3) := ⟨σ, hσalt⟩
      let τA : alternatingGroup (Fin 3) := σA * σA
  
      have hσ0 : σ 0 = (1 : Fin 3) := by
        simpa [hσ] using (by decide : (Equiv.swap (0 : Fin 3) (2 : Fin 3) * Equiv.swap (0 : Fin 3) (1 : Fin 3)) 0 = (1 : Fin 3))
      have hσ2_0 : (σ * σ) 0 = (2 : Fin 3) := by
        simpa [hσ] using (by decide : ((Equiv.swap (0 : Fin 3) (2 : Fin 3) * Equiv.swap (0 : Fin 3) (1 : Fin 3)) *
          (Equiv.swap (0 : Fin 3) (2 : Fin 3) * Equiv.swap (0 : Fin 3) (1 : Fin 3))) 0 = (2 : Fin 3))
      have hσ_ne_one : σ ≠ (1 : Equiv.Perm (Fin 3)) := by
        intro h
        have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
        simpa [hσ0] using this
      have hσ2_ne_one : σ * σ ≠ (1 : Equiv.Perm (Fin 3)) := by
        intro h
        have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
        simpa [hσ2_0] using this
      have hσ2_ne_σ : σ * σ ≠ σ := by
        intro h
        have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
        simpa [hσ0, hσ2_0] using this
  
      have hcard : Fintype.card (alternatingGroup (Fin 3)) = 3 := by
        simpa using (card_alternatingGroup (α := Fin 3))
  
      have hσA_ne_one : (σA : alternatingGroup (Fin 3)) ≠ 1 := by
        intro h
        have := congrArg (fun g : alternatingGroup (Fin 3) => ((g : Equiv.Perm (Fin 3)) 0)) h
        simpa [σA, hσ0] using this
      have hτA_ne_one : (τA : alternatingGroup (Fin 3)) ≠ 1 := by
        intro h
        have := congrArg (fun g : alternatingGroup (Fin 3) => ((g : Equiv.Perm (Fin 3)) 0)) h
        simpa [τA, σA, hσ2_0] using this
      have hτA_ne_σA : (τA : alternatingGroup (Fin 3)) ≠ σA := by
        intro h
        have := congrArg (fun g : alternatingGroup (Fin 3) => ((g : Equiv.Perm (Fin 3)) 0)) h
        simpa [τA, σA, hσ0, hσ2_0] using this
  
      let s : Finset (alternatingGroup (Fin 3)) := {1, σA, τA}
      have hs_card3 : s.card = 3 := by
        have hσA_not_mem : (σA : alternatingGroup (Fin 3)) ∉ ({τA} : Finset (alternatingGroup (Fin 3))) := by
          simpa using hτA_ne_σA.symm
        have h1_not_mem : (1 : alternatingGroup (Fin 3)) ∉ (insert σA ({τA} : Finset (alternatingGroup (Fin 3)))) := by
          simp [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact hσA_ne_one.symm
          · exact hτA_ne_one.symm
        simp [s, Finset.card_insert_of_not_mem h1_not_mem, Finset.card_insert_of_not_mem hσA_not_mem]
      have hs_univ : s = (Finset.univ : Finset (alternatingGroup (Fin 3))) := by
        have hs_card : s.card = Fintype.card (alternatingGroup (Fin 3)) := by
          simpa [hcard] using hs_card3
        exact (Finset.card_eq_iff_eq_univ s).1 hs_card
  
      -- evaluate some words
      have hEval_nil : Adj3Eval 3 hn ([] : Adj3Word 3) = 1 := by
        simp [Adj3Eval, Adj3Word]
      have hEval_single : Adj3Eval 3 hn ([0] : Adj3Word 3) = σ := by
        simp [Adj3Eval, Adj3Word, σ]
      have hEval_two : Adj3Eval 3 hn ([0, 0] : Adj3Word 3) = σ * σ := by
        simp [Adj3Eval, Adj3Word, σ, mul_assoc]
  
      -- compute lengths
      have hlen_id : Adj3Length 3 hn (1 : Equiv.Perm (Fin 3)) = 0 := by
        apply le_antisymm
        · dsimp [Adj3Length]
          apply Nat.sInf_le
          refine ⟨[], ?_, ?_⟩
          · simp
          · simpa [hEval_nil]
        · exact Nat.zero_le _
  
      have hlen_σ : Adj3Length 3 hn σ = 1 := by
        apply le_antisymm
        · dsimp [Adj3Length]
          apply Nat.sInf_le
          refine ⟨[0], ?_, ?_⟩
          · simp
          · simpa [hEval_single]
        ·
          have hnonempty : ({k : ℕ | ∃ w : Adj3Word 3, w.length = k ∧ Adj3Eval 3 hn w = σ} : Set ℕ).Nonempty := by
            refine ⟨1, ?_⟩
            refine ⟨[0], ?_, ?_⟩
            · simp
            · simpa [hEval_single]
          have hk_mem : Adj3Length 3 hn σ ∈ ({k : ℕ | ∃ w : Adj3Word 3, w.length = k ∧ Adj3Eval 3 hn w = σ} : Set ℕ) :=
            Nat.sInf_mem hnonempty
          rcases hk_mem with ⟨w, hwlen, hwEval⟩
          have hk_ne0 : Adj3Length 3 hn σ ≠ 0 := by
            intro hk0
            have hw0 : w = [] := by
              have : w.length = 0 := by simpa [hk0] using hwlen
              exact word_eq_nil_of_length_eq_zero w this
            have : (1 : Equiv.Perm (Fin 3)) = σ := by
              simpa [hw0, hEval_nil] using hwEval
            exact hσ_ne_one this.symm
          have hkpos : 0 < Adj3Length 3 hn σ := Nat.pos_of_ne_zero hk_ne0
          simpa using (Nat.succ_le_iff.2 hkpos)
  
      have hlen_σ2 : Adj3Length 3 hn (σ * σ) = 2 := by
        apply le_antisymm
        · dsimp [Adj3Length]
          apply Nat.sInf_le
          refine ⟨[0, 0], ?_, ?_⟩
          · simp
          · simpa [hEval_two]
        ·
          have hnonempty : ({k : ℕ | ∃ w : Adj3Word 3, w.length = k ∧ Adj3Eval 3 hn w = σ * σ} : Set ℕ).Nonempty := by
            refine ⟨2, ?_⟩
            refine ⟨[0, 0], ?_, ?_⟩
            · simp
            · simpa [hEval_two]
          have hk_mem : Adj3Length 3 hn (σ * σ) ∈
              ({k : ℕ | ∃ w : Adj3Word 3, w.length = k ∧ Adj3Eval 3 hn w = σ * σ} : Set ℕ) :=
            Nat.sInf_mem hnonempty
          rcases hk_mem with ⟨w, hwlen, hwEval⟩
          have hk_ne0 : Adj3Length 3 hn (σ * σ) ≠ 0 := by
            intro hk0
            have hw0 : w = [] := by
              have : w.length = 0 := by simpa [hk0] using hwlen
              exact word_eq_nil_of_length_eq_zero w this
            have : (1 : Equiv.Perm (Fin 3)) = σ * σ := by
              simpa [hw0, hEval_nil] using hwEval
            exact hσ2_ne_one this.symm
          have hk_ne1 : Adj3Length 3 hn (σ * σ) ≠ 1 := by
            intro hk1
            have hw1len : w.length = 1 := by simpa [hk1] using hwlen
            cases w with
            | nil =>
                simp at hw1len
            | cons a t =>
                cases t with
                | nil =>
                    have ha0 : (a : ℕ) = 0 := by
                      have : (a : ℕ) < 1 := by
                        simpa using a.isLt
                      exact Nat.lt_one_iff.mp this
                    have ha : a = (0 : Fin (3 - 2)) := by
                      ext
                      simpa [ha0]
                    have hEval_a : Adj3Eval 3 hn [a] = σ := by
                      simpa [Adj3Eval, Adj3Word, σ, ha]
                    have : σ = σ * σ := by
                      simpa [hEval_a] using hwEval
                    exact hσ2_ne_σ this.symm
                | cons b u =>
                    simp at hw1len
          exact (Nat.two_le_iff _).2 ⟨hk_ne0, hk_ne1⟩
  
      -- compute diameter by reducing to s
      -- rewrite Finset.univ
      rw [Adj3Diameter, ← hs_univ]
      -- simplify the sup over {1, σA, τA}
      -- First rewrite lengths for these subgroup elements
      have hlen_σA : Adj3Length 3 hn ((σA : alternatingGroup (Fin 3)) : Equiv.Perm (Fin 3)) = 1 := by
        simpa [σA] using hlen_σ
      have hlen_τA : Adj3Length 3 hn ((τA : alternatingGroup (Fin 3)) : Equiv.Perm (Fin 3)) = 2 := by
        -- coe τA is σ*σ
        --
        simpa [τA, σA] using hlen_σ2
      -- now compute sup
      simp [s, hlen_id, hlen_σA, hlen_τA, max_assoc, max_left_comm, max_comm]
  
    simpa [hn] using hmain
