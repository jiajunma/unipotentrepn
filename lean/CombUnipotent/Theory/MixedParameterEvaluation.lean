import CombUnipotent.Theory.MixedParameterInduction

/-! # Coherent evaluation on the opposite chart and the missing signatures -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

/-- The components of coherent evaluation are indexed by the actual
representatives. Each representative occurs as a basal value. -/
structure TranslationAt (k : Key) (U : Type) where
  problem : Packet
  partition : problem.xs = k.xs
  kind : problem.s = k.s
  signs : problem.z = k.z
  ev : problem.cut.V →ₗ[ℂ] (U → ℂ)
  basal : ∀ i : U, ∃ x, ev x = Pi.single i 1

namespace TranslationAt
variable {k : Key} {U : Type} (e : TranslationAt k U)

include e in
/-- Finiteness of the label set follows from evaluation, including
when the opposite chart has no members. -/
theorem finite : Finite U := by
  choose v hv using e.basal
  have hl : LinearIndependent ℂ (e.ev ∘ v) := by
    rw [show e.ev ∘ v = fun i ↦ Pi.single i 1 from funext hv]
    exact Pi.linearIndependent_single_one U ℂ
  exact (hl.of_comp e.ev).finite

def packet (i : Branch) : Packet :=
  letI := e.finite
  {e.problem with i := i, U := U, irreds := Fintype.ofFinite U, ev := e.ev}

end TranslationAt

variable {D : LocalData} {k : Key} {U : Type} {i : Branch}

def Evaluated (D : LocalData) (k : Key) (U : Type) (i : Branch) : Prop :=
  ∃ e : TranslationAt k U, e.packet i ∈ D.packets

theorem Evaluated.connected (h : Evaluated D k U i) : Connected D U k.xs k.s k.z i := by
  obtain ⟨e,he⟩ := h
  exact ⟨_,he,⟨Equiv.refl _⟩,e.partition,e.kind,e.signs,rfl⟩

section
variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (f : Key → Bool)

def Opposite (k : Key) : Prop := Exceptional k.xs k.s →
  Evaluated (scope b r) k ((charts b r (opposite f)).Unip k.xs k.s k.z) .II

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem opposite_second (o : Opposite b r f k) : Second b r f k (scope b r) :=
  fun he ↦ (o he).connected

theorem opposite_empty (o : Opposite b r f k) (he : Exceptional k.xs k.s) :
    IsEmpty ((charts b r (opposite f)).Unip k.xs k.s k.z) :=
  oriented_empty (S := stage b k (f k)) (opposite_second b r f o he) he

def of_evaluation {L : A.Linear} (v : SectionData b r f k L)
    (o : Opposite b r f k) (m : StableBound b r f k) : Sections b r f k L :=
  .of_stable v (opposite_second b r f o) m
end

end BMSZ.Theory.MixedParameter
