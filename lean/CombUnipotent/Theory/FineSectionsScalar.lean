import CombUnipotent.Theory.FineSectionsSmooth
import CombUnipotent.Theory.GLPrincipal

/-! # The scalar compact picture at the actual parabolic intersection -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

open GLUnitary (FromCharacter)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Action G} {Q : Subgroup G} {φ : Q →* ℂ}
    (M : FromCharacter Q φ X)

/-- The map from the compact stabilizer back to the parabolic. -/
def toParabolic (Q K : Subgroup G) : Q.comap K.subtype →* Q where
  toFun h := ⟨h.val.val,h.prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The restriction map in the scalar section model used by the project. -/
def restrict : X.V →L[ℂ] C(M.K,ℂ) := M.sections.restrict

/-- All smooth scalar functions satisfying the compact covariance law
of this inducing character, in the existing compact section model. -/
def Smooth : Prop :=
  FullScalar (restrict M) (Q.comap M.K.subtype) (fun h ↦ φ (toParabolic _ _ h))
    (Extension.smooth {d | Direction d})

theorem extends_compact (hs : Smooth M) :
    FineExterior.Extends M M.K.subtype (Q.comap M.K.subtype).subtype
      (fun h ↦ φ (toParabolic _ _ h)) := by
  intro f hc hf hcov
  exact realizes (X := X) hs (fun _ h ↦ h)
    (fun s ↦ ⟨s,rfl,rfl⟩) f hc hf hcov

/-- Actual normalized sections restricted along the inclusion of
the compact group. The stabilizer is the computed intersection. -/
def picture [CompactSpace ↥(Q.comap M.K.subtype)] (hs : Smooth M)
    (hc : Continuous M.split.δ) :
    FineExterior.Picture M.K.subtype (Q.comap M.K.subtype).subtype
      (fun h ↦ φ (toParabolic _ _ h)) X :=
  FineExterior.normalized M (fun x ↦ ⟨x,rfl⟩) (toParabolic Q M.K) (fun _ ↦ rfl)
    (hc.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    (fun _ ↦ rfl) (extends_compact M hs)

/-- The same extension law when the intersection is presented as a subgroup
of the ambient group, convenient for products of GL blocks. -/
theorem extends_inf (hs : Smooth M) :
    FineExterior.Extends M M.K.subtype
      (Subgroup.inclusion (inf_le_right : Q ⊓ M.K ≤ M.K))
      (fun h ↦ φ (Subgroup.inclusion inf_le_left h)) := by
  intro f hk hf hcov
  exact realizes (X := X) hs (fun _ h ↦ h)
    (fun s ↦ ⟨⟨s.val.val,s.prop,s.val.prop⟩,rfl,rfl⟩) f hk hf hcov

theorem principal_full {χ : G →* ℂ} (D : GLPrincipal.Data Q χ X)
    [CompactSpace ↥(Q ⊓ D.model.K : Subgroup G)] (hs : Smooth D.model)
    (hc : Continuous D.model.split.δ) : D.Full := by
  apply D.full_of_normalized _ (extends_inf _ hs)
  exact hc.comp (continuous_subtypeVal.subtype_mk _)

end BMSZ.Theory.FineSections
