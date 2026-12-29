import CombUnipotent.Annihilator.NestedProof
import CombUnipotent.Annihilator.Lift
import CombUnipotent.Annihilator.VermaTriangle

/-! # Central blocks and Verma spanning at an arbitrary weight -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards
open Wall Module RealTorus.Coherent
open scoped Classical

theorem block_full {D : LieData} {B : Flag D} {R : B.Roots} {I : Type}
    {Y : HighestLabels B I} (Z : Standards R Y) (c : Central R) (ν : B.Weight) :
  Products.block Y.obj (c.χ ν) =
        basal (irrBasis I) (Set.range fun w : R.weyl ↦ Z.label (w.val ν)) :=
  by
    unfold Products.block
    congr 1
    ext i
    change Generalized (c.χ ν) (Y.obj i) ↔ i ∈ Set.range (fun w : R.weyl ↦ Z.label (w.val ν))
    constructor
    · intro h
      obtain ⟨μ, rfl⟩ := Z.label_surjective i
      have hχ : c.χ ν = c.χ μ :=
        h.unique ((Z.classification_all c).2 μ) (Y.simple (Z.label μ)).1
      obtain ⟨w, hw⟩ := (R.centre_orbits c ν μ).1 hχ
      exact ⟨w, congrArg Z.label hw⟩
    · rintro ⟨w, hw⟩
      rw [← hw]
      have hχ : c.χ ν = c.χ (w.val ν) := (R.centre_orbits c ν (w.val ν)).2 ⟨w, rfl⟩
      rw [hχ]
      exact (Z.classification_all c).2 (w.val ν)

theorem orbit_span {D : LieData} {B : Flag D} {R : B.Roots} {I : Type}
    {Y : HighestLabels B I} (Z : Standards R Y) (ν : B.Weight) (S : Submodule ℂ (KGroup I))
    (h : ∀ w : R.weyl, Z.verma (w.val ν) ∈ S) :
  basal (irrBasis I) (Set.range fun w : R.weyl ↦ Z.label (w.val ν)) ≤ S :=
  by
    have := R.root_geometry.finite
    obtain ⟨r, hr⟩ := Z.ordered_factors R.lowered R.positive_cartan R.centre_theorem Z.label_surjective ν
    apply triangular_span S (fun w : R.weyl ↦ Z.label (w.val ν)) r (fun w ↦ Z.factors (w.val ν))
    · exact h
    · exact hr

end BMSZ.Counting.Continuation.AV.Standards
