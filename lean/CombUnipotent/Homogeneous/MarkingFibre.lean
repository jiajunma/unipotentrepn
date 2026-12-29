import CombUnipotent.Homogeneous.MarkingIntegral
import CombUnipotent.Homogeneous.LiftRank
import CombUnipotent.Analysis.IntegralCycleReflectionGeometric

/-! # Support of the marked cycle on the full list of orbit representatives -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

open Orbit.MYD _root_.ILS
variable {γ : RootType} {E F : ILS} {η : G →* ℂ} {ν : H →* ℂ}
  {a : (source C xs).points}
  {e : Cycle.Datum s ((source C xs).matrix a)}
  {d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j)}
  {v : AC.KGroup (dualCover t) xs}
  {m : MarkedCycle}

theorem paired_span (h : (v,m) ∈ Stabilizer.paired (dualCover t) (orbitRanks P xs) b ν) :
    m ∈ fibreSpan b xs P.gradingSignature := by
  let J := (orbitRanks_placed P xs).index (dualCover t)
  suffices ∀ p : AC.KGroup (dualCover t) xs × MarkedCycle,
      p ∈ Stabilizer.paired (dualCover t) (orbitRanks P xs) b ν →
        p.2 ∈ fibreSpan b xs P.gradingSignature from this _ h
  intro p hp
  induction hp using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨j,d,E,hf,hu,_,rfl⟩ := hp
    have hx := J.slice j
    have hc := (orbitRanks P xs).column j j.prop
    exact fibreSpan_mem ⟨E,hu,shape_of_fit hx hc hf,(signature_eq hx hc.nilpotent hf).symm,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy

theorem marking_orbit (hr : Realizes P b) (ht : MYD.Typed b F)
    (hc : SYD.HasShape F.unmark xs) (hz : SYD.sig F.unmark = P.gradingSignature) :
    ∃ j : (orbitRanks P xs).points, Fits P ((orbitRanks P xs).matrix j) F := by
  obtain ⟨x,hx,hc',hF⟩ := (matrix_iff hr).mpr ⟨ht.signed,hz,hc⟩
  let j : (orbitRanks P xs).points := ⟨_,orbitRanks_fits hx hc' hF⟩
  have hj := (orbitRanks_placed P xs).2 j j.prop
  obtain ⟨U,hu,he⟩ := hj.2
  have hp : SYD.point F.unmark = SYD.point U.unmark := he.symm
  exact ⟨j,fun n a ha ↦ (hF n a ha).trans ((point_iff hF hu).mp hp n a ha)⟩

end BMSZ.Homogeneous
