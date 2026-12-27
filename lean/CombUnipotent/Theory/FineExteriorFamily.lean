import CombUnipotent.Theory.FineExteriorProjection
import CombUnipotent.Theory.FineFamily

/-! # Exterior and spherical families for the compact multiplicity statistic -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard block signDet Piece realCharacter)
open Matrix TypeA
variable {b : DualPart} {hb : b.SortedGE} {I : Type} [LinearOrder I] [Fintype I]

open MeasureTheory

variable {G K H : Type} [Group G] [Group H] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The compact group, its normalized Haar measure and its regular
action on the given category are independent of the GL painting. -/
structure Compact (A : CharacterSpace G) (i : K →* G) where
  dk : Measure K
  [prob : IsProbabilityMeasure dk]
  [haar : dk.IsMulLeftInvariant]
  reg : ∀ Z ∈ A.cw, Regular i Z

attribute [instance] Compact.prob Compact.haar

namespace Compact
variable {A : CharacterSpace G} {i : K →* G} {r : H →* K} {X : Action G}
    (C : Compact A i)

/-- All exterior degrees, with the common twist pulled back to the compact group. -/
def exterior (ρ : K →* Matrix I I ℂ) (χ : K →* ℂ)
    (hρ : Continuous ρ) (hχ : Continuous χ) : Family A where
  K := K
  dk := C.dk
  incl := i
  reg := C.reg
  J := Fin (Fintype.card I + 1)
  R := types ρ χ
  fd := typesFinite ρ χ
  strong _ := fine_continuous ρ χ hρ hχ

/-- Only the trivial compact type is needed for the quaternionic packets. -/
def spherical : Family A where
  K := K
  dk := C.dk
  incl := i
  reg := C.reg
  J := Unit
  R := FineExterior.spherical K
  fd := sphericalFinite
  strong _ _ := continuous_const

/-- Counting (2.4) on a real GL packet yields degree one. -/
theorem exterior_one {e : I ≃ Slots b} {ρ : K →* Matrix I I ℂ}
    (Q : Projection e r ρ) (p : AR (diagram b hb)) (χ : K →* ℂ)
    (P : Picture i r (fun h ↦ χ (r h) * realCharacter p (Q.q h)) X)
    (hρ : Continuous ρ) (hχ : Continuous χ) :
    (C.exterior ρ χ hρ hχ).Admissible X ∧ (C.exterior ρ χ hρ hχ).degree X = 1 := by
  obtain ⟨hf,_,hm⟩ := Q.multiplicity p χ P hρ hχ
  exact ⟨hf,hm⟩

/-- The ordinary, untwisted variants in types B, C and D. -/
theorem ordinary_one {e : I ≃ Slots b} {ρ : K →* Matrix I I ℂ}
    (Q : Projection e r ρ) (p : AR (diagram b hb))
    (P : Picture i r (fun h ↦ realCharacter p (Q.q h)) X)
    (hρ : Continuous ρ) :
    (C.exterior ρ 1 hρ continuous_const).Admissible X ∧
      (C.exterior ρ 1 hρ continuous_const).degree X = 1 := by
  apply C.exterior_one Q p
  simpa using P

/-- Counting (2.4) on a quaternionic GL packet yields degree one. -/
theorem spherical_one (P : Picture i r (fun _ ↦ 1) X) :
    C.spherical.Admissible X ∧ C.spherical.degree X = 1 :=
  ⟨P.spherical_finite,P.spherical_mass⟩

end Compact

end BMSZ.Theory.FineExterior
