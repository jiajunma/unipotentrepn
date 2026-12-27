import CombUnipotent.Analysis.IntegralCompactStage

/-! # Construction of the bounded category entering Lemma 10.8 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open _root_.ILS BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} {I : Type} [Fintype I] {P : Paths S.V S.G I}
  {Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle}

variable {G : Type*} [Group G] {s : BMSZ.ClassicalSpace.PolarOrbit.Cover G S.space}
  {ρ : S.native.K →* G} {xs : DualPart}
  {R : Cycle.Reduced.{0} s xs MarkedCycle} {O : OrbitRanks S.V xs}

/-- The two external primitive ideal facts are stated on the underlying
representations, independently of the calculation of marked cycles. -/
structure Annihilators (S : Stage) (P : Paths S.V S.G I) (O : OrbitRanks S.V xs) : Prop where
  bk : ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle}
    {d : S.R →ₐ[ℂ] Module.End ℂ X}, S.cycles.has t v → Nontrivial X →
    Positive.Irreducible (fun g ↦ (t g).toLinearMap) → InductionStep.Compatible S.dirs t d →
    InductionStep.Infinitesimal d S.center.incl (S.center.character S.rows) →
    algebraicAnn S.native.K.subtype t d = S.ideal
  vogan : ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle}
    {d : S.R →ₐ[ℂ] Module.End ℂ X}, S.cycles.has t v → Nontrivial X →
    Positive.Irreducible (fun g ↦ (t g).toLinearMap) → InductionStep.Compatible S.dirs t d →
    algebraicAnn S.native.K.subtype t d = S.ideal →
    ∃ (F : Layers S.V X), Layers.Good P S.native.K.subtype t F ∧
      ∃ j ∈ O.points, point (O.matrix j) ∈ Module.support (Poly S.V) F.Gr

/-- Equivariance of the noncompact directions on the real group. -/
def DirectionLaw (S : Stage) (P : Paths S.V S.G I)
    (s : BMSZ.ClassicalSpace.PolarOrbit.Cover G S.space) (ρ : S.native.K →* G) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
    (t : S.G →* (Y →L[ℂ] Y)), (∀ x, Continuous fun g ↦ t g x) →
      Covariant s ρ P S.native.K.subtype t

def category (c : RealMatrix s ρ)
    (h : S.cycles = stageCycles S P (R.associated c.covers))
    (hl : LinearPaths P) (he : DirectionLaw S P s ρ) (ho : R.Forgets O)
    (ha : Annihilators S P O) : Category S where
  J := I
  P := P
  orbit := xs
  ranks := O
  primitive := by
    refine ⟨?_,ha.bk,ha.vogan⟩
    intro X _ _ _ t v hv F hF
    obtain ⟨hs,hv⟩ := (stage_read h t v).mp hv
    have := hv.1.group
    have := hv.1.poly
    have := hv.1.separated
    exact weak_read hF c hl (he t hs) ho hv

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
