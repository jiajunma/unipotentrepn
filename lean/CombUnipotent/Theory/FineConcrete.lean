import CombUnipotent.Theory.FineExteriorGenuine

/-! # Compute both compact multiplicities before the comparison of principal series -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory TypeA

namespace FineExterior
open GoodUnitary (Slots)
open GLUnitary (realCharacter)
variable {G : Type} [Group G] {A : CharacterSpace G} {X : Action G} {c : Family A}

/-- Compact section data, with a common test family fixed on the entire
block. A full principal series may have a finer composition of the
linear dimension than its parabolic quotient. -/
inductive Model (X : Action G) : Family A → Prop
  | ordinary {b : DualPart} {hb : b.SortedGE} {K H I : Type}
      [Group K] [Group H] [LinearOrder I] [Fintype I]
      [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
      [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {i : K →* G} {r : H →* K} {e : I ≃ Slots b} {ρ : K →* Matrix I I ℂ}
      (C : Compact A i) (Q : Projection e r ρ) (p : AR (diagram b hb))
      (P : Picture i r (fun h ↦ realCharacter p (Q.q h)) X) (hρ : Continuous ρ) :
      Model X (C.exterior ρ 1 hρ continuous_const)
  | genuine {b : DualPart} {hb : b.SortedGE} {K H I : Type}
      [Group K] [Group H] [LinearOrder I] [Fintype I]
      [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
      [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {i : K →* G} {r : H →* K} {e : I ≃ Slots b} {ρ : K →* Matrix I I ℂ}
      {χ : K →* ℂ}
      (C : Compact A i) (Q : Projection e r ρ) (p : AR (diagram b hb)) (hs : Half ρ χ)
      (P : Picture i r (fun h ↦ GLUnitary.chi _ (Q.lift hs h) * realCharacter p (Q.q h)) X)
      (hρ : Continuous ρ) (hχ : Continuous χ) :
      Model X (C.exterior (conjugate ρ) χ (conjugate_continuous hρ) hχ)
  | spherical {K H : Type} [Group K] [Group H]
      [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
      [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {i : K →* G} {r : H →* K}
      (C : Compact A i) (P : Picture i r (fun _ ↦ 1) X) :
      Model X C.spherical

theorem Model.one (m : Model X c) : c.Admissible X ∧ c.degree X = 1 := by
  cases m with
  | ordinary C Q p P hρ => exact C.ordinary_one Q p P hρ
  | genuine C Q p hs P hρ hχ => exact C.genuine_one Q p hs P hρ hχ
  | spherical C P => exact C.spherical_one P

end FineExterior

end BMSZ.Theory
