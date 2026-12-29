import CombUnipotent.Annihilator.BorelWitness
import CombUnipotent.Annihilator.CentreReduction

/-! # Weyl labels for simple modules admitting a finite Borel space
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- One nonzero finite Borel space in the given simple witness is sufficient.
There is no dominance or regularity assumption on the central parameter. -/
theorem ideal_of_borel_space (c : Central R) {ν : B.Weight} {M : Fibre D.U}
    (s : M.Simple) (h : TypeAPacket.Over (c.χ ν) M.ann)
    {W : Submodule ℂ M.V} (hw : B.BorelStable M W)
    (hf : FiniteDimensional ℂ W) (hn : W ≠ ⊥) :
    ∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = M.ann := by
  obtain ⟨μ, hm⟩ := R.simple_quotient_of_borel s hw hf hn
  have he := (R.unique_quotient hm (Z.quotient μ)).ann_eq
  rw [he] at h
  obtain ⟨w, hw⟩ := Z.orbit_of_head c R.centre_orbits h
  exact ⟨w, by rw [hw, he]⟩

theorem ideal_of_finite_simple (c : Central R) {ν : B.Weight} {M : Fibre D.U}
    (s : M.Simple) (h : TypeAPacket.Over (c.χ ν) M.ann)
    [FiniteDimensional ℂ M.V] :
    ∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = M.ann := by
  letI := s.1
  exact Z.ideal_of_borel_space c s h (W := ⊤)
    (fun _ _ _ ↦ Submodule.mem_top) inferInstance top_ne_bot

end BMSZ.Counting.Continuation.AV.Standards
