import CombUnipotent.Theory.TypeAPacketAtlas
import CombUnipotent.Theory.ReductionLevi

/-! # Equivariant transport on the normalized section space -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open InducedUnitary MeasureTheory

variable {H G : Type} [Group H] [Group G] {X Y Z : Action G}

variable [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {V : Action H}

def sections (m : Action.Match X Y) (s : Sections D V Y) : Sections D V X where
  realize := s.realize.comp m.f
  faithful := s.faithful.comp m.top.injective
  levi := s.levi
  covariance q g x := s.covariance q g (m.f x)
  translate g a x := by
    rw [ContinuousLinearMap.comp_apply,m.intertwines,s.translate]
    rfl

def characterModel {χ : Q →* ℂ} (m : Action.Match X Y)
    (s : GLUnitary.FromCharacter Q χ Y) : GLUnitary.FromCharacter Q χ X where
  K := s.K
  dk := s.dk
  split := s.split
  sections := sections m s.sections
  identity := s.identity

def trivialModel (m : Action.Match X Y) (s : GoodUnitary.FromTrivial Q Y) :
    GoodUnitary.FromTrivial Q X where
  K := s.K
  dk := s.dk
  split := s.split
  sections := sections m s.sections

end BMSZ.Theory.TypeAPacket
