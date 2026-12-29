import CombUnipotent.Homogeneous.ExtendMap

/-! # Full faithfulness and essential surjectivity of algebraic pullback -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

variable (q : OrbitFamily U r C)

theorem Hom.extend_evaluate (f : E.Hom F) : extend (f.evaluate q) = f :=
  Hom.determined (extend_origin _)

theorem evaluate_extend (φ : Datum.Intertwiner (E.pullback q) (F.pullback q)) :
    (extend φ).evaluate q = φ :=
  Datum.Intertwiner.ext fun x ↦ LinearMap.congr_fun (extend_origin φ) x

/-- Evaluation at the origin, with the full stabilizer, in both directions. -/
def intertwinerEquiv (E F : Bundle U r C) :
    E.Hom F ≃ Datum.Intertwiner (E.pullback q) (F.pullback q) where
  toFun := Hom.evaluate q
  invFun := extend
  left_inv f := f.extend_evaluate q
  right_inv := evaluate_extend q

/-- Morphisms on the pullback with their full descent condition. -/
def pullEquiv (E F : Bundle U r C) :
    E.Hom F ≃ Datum.Hom (E.pullback q) (F.pullback q) :=
  (intertwinerEquiv q E F).trans (Datum.evaluation _ _).symm

theorem pullEquiv_apply (f : E.Hom F) : pullEquiv q E F f = f.pull q := rfl

theorem pull_id (E : Bundle U r C) :
    (Hom.id E).pull q = Datum.Hom.id (E.pullback q) :=
  Datum.Hom.ext fun _ _ ↦ rfl

theorem pull_comp (g : F.Hom H) (f : E.Hom F) :
    (g.comp f).pull q = (g.pull q).comp (f.pull q) :=
  Datum.Hom.ext fun _ v ↦ LinearMap.congr_fun (Hom.comp_base g f) v

theorem pullback_associated (A : Stabilizer.Entry U r) :
    (associatedBundle q A).pullback q = associated A := by
  rw [pullback,associated_fibre]

/-- Every polynomial datum is isomorphic to a pullback, via its own
transport maps. This is an isomorphism in the descent category. -/
theorem essential (D : Datum U r) :
    ∃ (E : Bundle U r C) (f : Datum.Hom D (E.pullback q)) (g : Datum.Hom (E.pullback q) D),
      g.comp f = Datum.Hom.id D ∧ f.comp g = Datum.Hom.id (E.pullback q) := by
  refine ⟨associatedBundle q D.fibre,?_⟩
  rw [pullback_associated]
  exact ⟨D.trivialize,D.restore,D.restore_trivialize,D.trivialize_restore⟩

end Bundle

end BMSZ.Homogeneous
