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

theorem Adj3Diameter_5 : Adj3Diameter 5 (by decide : 3 ≤ 5) = 6 := by
    classical
    set hn : 3 ≤ 5 := by decide
  
    have hsurj :
        ∀ g : alternatingGroup (Fin 5),
          ∃ k : Fin 7, ∃ f : Fin k.1 → Fin 3,
            Adj3Eval 5 hn (List.ofFn f) = (g : Equiv.Perm (Fin 5)) := by
      native_decide
  
    have hdiam_le : Adj3Diameter 5 hn ≤ 6 := by
      classical
      unfold Adj3Diameter
      refine (Finset.sup_le_iff).2 ?_
      intro g hg
      rcases hsurj g with ⟨k, f, hf⟩
      have hk : k.1 ≤ 6 := by
        exact Nat.lt_succ_iff.mp (by simpa using k.isLt)
      have hlen_le_k : Adj3Length 5 hn (g : Equiv.Perm (Fin 5)) ≤ k.1 := by
        unfold Adj3Length
        refine Nat.sInf_le ?_
        refine ⟨List.ofFn f, ?_, hf⟩
        simp
      exact le_trans hlen_le_k hk
  
    -- generators are even
    have hadj : ∀ i : Fin 3, adj3Perm 5 hn i ∈ alternatingGroup (Fin 5) := by
      intro i
      have hab : adj3Pos0 5 hn i ≠ adj3Pos1 5 hn i := by
        intro h
        have : (i.1 : ℕ) = i.1 + 1 := by
          simpa [adj3Pos0, adj3Pos1] using congrArg Fin.val h
        exact (ne_of_lt (Nat.lt_succ_self i.1)) this
      have hac : adj3Pos0 5 hn i ≠ adj3Pos2 5 hn i := by
        intro h
        have : (i.1 : ℕ) = i.1 + 2 := by
          simpa [adj3Pos0, adj3Pos2] using congrArg Fin.val h
        have hlt : i.1 < i.1 + 2 := Nat.lt_add_of_pos_right (n := i.1) (k := 2) (by decide)
        exact (ne_of_lt hlt) this
      refine (Equiv.Perm.mem_alternatingGroup).2 ?_
      simp [adj3Perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, hab, hac]
  
    -- any evaluated word is even
    have hEval_mem : ∀ w : Adj3Word 5, Adj3Eval 5 hn w ∈ alternatingGroup (Fin 5) := by
      classical
      have hFold :
          ∀ (w : Adj3Word 5) (g : Equiv.Perm (Fin 5)),
            g ∈ alternatingGroup (Fin 5) →
              w.foldl (fun g i => g * adj3Perm 5 hn i) g ∈ alternatingGroup (Fin 5) := by
        intro w
        induction w with
        | nil =>
            intro g hg
            simpa using hg
        | cons i w ih =>
            intro g hg
            have hg' : g * adj3Perm 5 hn i ∈ alternatingGroup (Fin 5) :=
              Subgroup.mul_mem (alternatingGroup (Fin 5)) hg (hadj i)
            simpa [List.foldl] using ih (g * adj3Perm 5 hn i) hg'
      intro w
      unfold Adj3Eval
      simpa using hFold w 1 (by simpa using (Subgroup.one_mem (alternatingGroup (Fin 5))))
  
    obtain ⟨f0, hnoOfFn⟩ :
        ∃ f0 : Fin 6 → Fin 3,
          (∀ k : Fin 6, ∀ f : Fin k.1 → Fin 3,
            Adj3Eval 5 hn (List.ofFn f) ≠ Adj3Eval 5 hn (List.ofFn f0)) := by
      native_decide
  
    let w0 : Adj3Word 5 := List.ofFn f0
    let p0 : Equiv.Perm (Fin 5) := Adj3Eval 5 hn w0
    have hp0mem : p0 ∈ alternatingGroup (Fin 5) := by
      simpa [p0] using hEval_mem w0
    let g0 : alternatingGroup (Fin 5) := ⟨p0, hp0mem⟩
  
    have hnoList : ∀ w : Adj3Word 5, w.length < 6 → Adj3Eval 5 hn w ≠ p0 := by
      intro w hw
      have := hnoOfFn ⟨w.length, hw⟩ (List.get w)
      simpa [p0, w0, List.ofFn_get] using this
  
    have hp0_len_le : Adj3Length 5 hn p0 ≤ 6 := by
      unfold Adj3Length
      refine Nat.sInf_le ?_
      refine ⟨w0, ?_, rfl⟩
      simp [w0]
  
    have hp0_len_ge : 6 ≤ Adj3Length 5 hn p0 := by
      classical
      by_contra h
      have hlt : Adj3Length 5 hn p0 < 6 := Nat.lt_of_not_ge h
      let S : Set ℕ := {k : ℕ | ∃ w : Adj3Word 5, w.length = k ∧ Adj3Eval 5 hn w = p0}
      have hSnonempty : S.Nonempty := by
        refine ⟨6, ?_⟩
        refine ⟨w0, ?_, rfl⟩
        simp [w0]
      have hsInf_mem : sInf S ∈ S := Nat.sInf_mem hSnonempty
      have hsInf_mem' : Adj3Length 5 hn p0 ∈ S := by
        simpa [Adj3Length, S] using hsInf_mem
      rcases hsInf_mem' with ⟨w, hwlen, hwEval⟩
      have hwlt : w.length < 6 := by
        simpa [hwlen] using hlt
      exact (hnoList w hwlt) hwEval
  
    have hp0_len : Adj3Length 5 hn p0 = 6 :=
      le_antisymm hp0_len_le hp0_len_ge
  
    have hdiam_ge : 6 ≤ Adj3Diameter 5 hn := by
      classical
      unfold Adj3Diameter
      have hle : Adj3Length 5 hn (g0 : Equiv.Perm (Fin 5)) ≤
          Finset.sup (Finset.univ : Finset (alternatingGroup (Fin 5)))
            (fun g : alternatingGroup (Fin 5) => Adj3Length 5 hn (g : Equiv.Perm (Fin 5))) :=
        Finset.le_sup (s := (Finset.univ : Finset (alternatingGroup (Fin 5))))
          (f := fun g : alternatingGroup (Fin 5) => Adj3Length 5 hn (g : Equiv.Perm (Fin 5)))
          (by simp)
      simpa [g0, hp0_len] using hle
  
    have hdiam : Adj3Diameter 5 hn = 6 := le_antisymm hdiam_le hdiam_ge
    simpa [hn] using hdiam
