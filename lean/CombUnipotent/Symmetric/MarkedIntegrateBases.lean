import CombUnipotent.Annihilator.Coherent
import CombUnipotent.Annihilator.EigenBasis
import Mathlib.Data.Fintype.EquivFin

/-! # Enveloping generators and weights of a reindexed eigenbasis -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Continuation.Wall
attribute [local instance 100] LieRing.ofAssociativeRing

theorem real_form_decompose {D : LieData} {A : SmoothGroup} (F : RealFormData A D) (Y : D.L) :
    ∃ X Z : A.lie, Y = F.j.map X + Complex.I • F.j.map Z := by
  obtain ⟨p, hp⟩ := F.form.2 Y
  obtain ⟨X, hX⟩ := p.1.2
  obtain ⟨Z, hZ⟩ := p.2.2
  refine ⟨X, Z, ?_⟩
  change p.1.val + Complex.I • p.2.val = Y at hp
  rw [← hp, ← hX, ← hZ]

theorem reindexed_multiset {ι J W : Type} [Fintype ι] [Fintype J] (w : ι → W) (e : ι ≃ J) :
    Finset.univ.val.map w = Finset.univ.val.map (fun j ↦ w (e.symm j)) := by
  calc
    Finset.univ.val.map w = (Finset.univ.val.map e.symm).map w := by
      rw [Multiset.map_univ_val_equiv]
    _ = Finset.univ.val.map (fun j ↦ w (e.symm j)) := by
      rw [Multiset.map_map] <;> rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
