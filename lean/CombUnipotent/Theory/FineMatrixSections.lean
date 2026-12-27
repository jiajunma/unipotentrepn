import CombUnipotent.Theory.FineMatrixHalf
import CombUnipotent.Theory.FineConcrete

/-! # Normalized compact pictures, with arbitrary positive characters -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open GLUnitary (FromCharacter)
open FineSections (toParabolic)
open FineExterior (Picture)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K Q : Subgroup G} {φ : Q →* ℂ} {X : Action G}

/-- Global or compact smooth scalar sections of the normalized
induced representation, with the specified maximal compact. -/
structure Sections (K Q : Subgroup G) (φ : Q →* ℂ) (X : Action G) where
  model : FromCharacter Q φ X
  compact : model.K = K
  modulus : Continuous model.split.δ
  smooth : FineSections.Smooth model ∨ FineSections.Global model

namespace Sections

/-- Actual extension on the intersection, using the smooth model. -/
def picture (Z : Sections K Q φ X) (hQ : IsClosed (Q : Set G)) (hφ : Continuous φ) :
    Picture K.subtype (Q.comap K.subtype).subtype
      (fun h ↦ φ (toParabolic _ _ h)) X := by
  obtain ⟨M,rfl,hδ,hs⟩ := Z
  letI := FineSections.compact_intersection M hQ
  apply Classical.choice
  rcases hs with hs|hs
  · exact ⟨FineSections.picture M hs hδ⟩
  · exact ⟨FineSections.globalPicture M hQ hδ hφ hs⟩

/-- A real positive character accounts for real exponents in the
minimal principal series. -/
def twist (δ : Q →* ℝ) (φ : Q →* ℂ) : Q →* ℂ :=
  (Complex.ofRealHom.toMonoidHom.comp δ) * φ

variable {δ : Q →* ℝ}

omit [IsTopologicalGroup G] in
theorem twist_continuous (hδ : Continuous δ) (hφ : Continuous φ) :
    Continuous (twist δ φ) :=
  (Complex.continuous_ofReal.comp hδ).mul hφ

/-- Twisting by a continuous positive character does not change the
compact restriction. This applies in particular to the positive and
negative exponents of the split Cartan. -/
def twistPicture (Z : Sections K Q (twist δ φ) X) (hQ : IsClosed (Q : Set G))
    (hp : ∀ q, 0 < δ q) (hδ : Continuous δ) (hφ : Continuous φ) :
    Picture K.subtype (Q.comap K.subtype).subtype (fun h ↦ φ (toParabolic _ _ h)) X := by
  letI : CompactSpace ↥(Q.comap K.subtype) := by
    rw [← Z.compact]
    exact FineSections.compact_intersection Z.model hQ
  let j := toParabolic Q K
  have hc : Continuous (δ.comp j) :=
    hδ.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  have he : (fun h ↦ twist δ φ (j h)) = fun h ↦ φ (j h) := by
    funext h
    have ht : δ (j h) = 1 := FineExterior.modulus _ (fun u ↦ hp (j u)) hc h
    change (δ (j h) : ℂ) * φ (j h) = _
    rw [ht,Complex.ofReal_one,one_mul]
  exact he ▸ Z.picture hQ (twist_continuous hδ hφ)

variable [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {A : CharacterSpace G} (B : FineExterior.Compact A K.subtype)

/-- Quaternionic block induction, including the spherical principal
series at real exponents. -/
theorem spherical (Z : Sections K Q (twist δ 1) X) (hQ : IsClosed (Q : Set G))
    (hp : ∀ q, 0 < δ q) (hδ : Continuous δ) : FineExterior.Model X B.spherical :=
  .spherical B (Z.twistPicture hQ hp hδ continuous_const)

theorem trivial (Z : Sections K Q 1 X) (hQ : IsClosed (Q : Set G)) :
    FineExterior.Model X B.spherical :=
  .spherical B (Z.picture hQ continuous_const)

end Sections

end BMSZ.Theory.FineMatrix
