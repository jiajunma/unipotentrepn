import CombUnipotent.Analysis.IntegralCompactThick

/-! # The weak reading for every good filtration of a bounded representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS
universe u
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {U : Type u} {H I : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [Group H] [Fintype I] {t : H →* (U →L[ℂ] U)} {P : Paths V H I} {i : K →* H}
  {F : Layers V U}
  (hF : Layers.Good P i t F)
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulRightInvariant] (c : RealMatrix s ρ) (ht : Layers.Admits dk i t)
variable [FiniteDimensional ℂ V] {xs : DualPart}
  {R : Cycle.Reduced.{u} s xs MarkedCycle} {O : OrbitRanks V xs} {v : MarkedCycle}

include c hF in
theorem read_all {B : Type*} [AddCommGroup B] [PartialOrder B]
    {Z : Associated.{u} (Poly V) K B} {w : B}
    (hd : Cycle.HasDomain Z s ρ xs) (hl : LinearPaths P) (he : Covariant s ρ P i t)
    (h : Layers.Computes P dk i Z t w) :
    Z.valid hF.compact ∧ Z.value hF.compact = w := by
  obtain ⟨A,hA,ha,_⟩ := h.2
  have hv := (hd _).mpr (valid_transfer hA c h.1 hl he hF ((hd _).mp ha))
  exact ⟨hv,h.read hF hv⟩

include hF in
theorem weak_read (hl : LinearPaths P) (he : Covariant s ρ P i t) (ho : R.Forgets O)
    (h : Layers.Computes P dk i (R.associated c.covers) t v) :
    O.reads F.Gr (forget v) := by
  obtain ⟨hv,rfl⟩ := read_all hF c (R.domain c.covers) hl he h
  exact ho.reads c.covers hv

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
