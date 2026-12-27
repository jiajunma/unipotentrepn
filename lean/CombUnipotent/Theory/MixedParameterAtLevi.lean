import CombUnipotent.Theory.MixedParameterFactor

/-! # Normalized sections at a fixed Levi homomorphism -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open InducedUnitary MeasureTheory
open Analysis.OpenCell.Compact (Direction)

/-- Fix the inducing homomorphism before the choice of section model. -/
structure AtLevi {G H : Type} [_root_.Group G] [_root_.Group H] [TopologicalSpace G]
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    (A : Decomposition Q dk) (l : Q →* H) (X : Action H) (Y : Action G) where
  realize : Y.V →L[ℂ] C(G,X.V)
  faithful : Function.Injective realize
  covariance : ∀ (q : Q) (a : G) x, realize x (q*a) =
    (Real.sqrt (A.δ q) : ℂ) • X.act (l q) (realize x a)
  translate : ∀ g a x, realize (Y.act g x) a = realize x (a*g)

namespace AtLevi
variable {G H : Type} [_root_.Group G] [_root_.Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {A : Decomposition Q dk} {l : Q →* H} {X : Action H} {Y Y' : Action G}
  (m : AtLevi A l X Y)

def sections : InducedUnitary.Sections A X Y where
  realize := m.realize
  faithful := m.faithful
  levi := l
  covariance := m.covariance
  translate := m.translate

def Full : Prop :=
  SmoothInduction.Full m.sections {d | Direction d}

def along (e : Action.Match Y' Y) : AtLevi A l X Y' where
  realize := (TypeAPacket.sections e m.sections).realize
  faithful := (TypeAPacket.sections e m.sections).faithful
  covariance := (TypeAPacket.sections e m.sections).covariance
  translate := (TypeAPacket.sections e m.sections).translate

theorem along_full (h : m.Full) (e : Action.Match Y' Y) (c : SmoothInduction.CompleteModel Y') :
    (m.along e).Full := by
  refine ⟨c,fun y ↦ h.smooth (e.f y),?_⟩
  intro f hf hg
  obtain ⟨x,hx⟩ := h.onto f hf hg
  obtain ⟨y,rfl⟩ := e.onto x
  exact ⟨y,hx⟩

end AtLevi

end BMSZ.Theory.MixedParameter
