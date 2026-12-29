import CombUnipotent.Annihilator.TranslationReduction

/-! # All factors lie in the orbit of the row parameter
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem wall_factor_orbit [Finite R.weyl] (z : B.Weight)
    (w : R.weyl)
    (i : I)
    (hi : i ∈ Z.factors (w.val z)) :
  ∃ u : R.weyl, Z.label (u.val z) = i := by
  obtain ⟨r, h⟩ :=
    Z.ordered_factors R.lowered R.positive_cartan R.centre_theorem Z.label_surjective z
  obtain ⟨l, hl, hn⟩ := h w
  have hi' := hl.mem_iff.mp hi
  rcases List.mem_cons.mp hi' with h' | h'
  · exact ⟨w, h'.symm⟩
  · obtain ⟨u, _, hu⟩ := hn i h'
    exact ⟨u, hu⟩

end BMSZ.Counting.Continuation.AV.Standards
