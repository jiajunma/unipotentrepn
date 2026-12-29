import CombUnipotent.Howe.ProjectionFirst

/-!
# Every predicted signed point and the zero orbit

For a reading on a nonzero action the finite vectors are dense,
so there is a first nonzero level in every good filtration.
When the prescribed complex orbit is zero this supplies all
predicted points and hence the marked equality.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult
attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

variable {ys : DualPart} (p : Paint ys)

theorem predicted_points (j : SYD.Point) (h : 0 < MYD.forget p.cycle j) :
    j ∈ (paintedRanks p).points := by
  have hy := Finsupp.mem_support_iff.mpr h.ne'
  rw [MYD.forget,Finsupp.lmapDomain_apply] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  obtain ⟨E,ht,hs,hz,he⟩ := fibreSpan_support (Homogeneous.paint_fibre p) x hx
  have hu : x ∈ (MYD.generator E).support := by rw [he]; simp
  have hx' : x = E.marked := by simpa [MYD.generator] using hu
  subst x
  apply Cycle.orbitRanks_mem.mpr
  apply (Cycle.indices_iff (FamilyBounds.kind (groupAt p.kind p.sign)) _).mpr
  refine ⟨E.unmark,?_,?_,?_,(forgetPoint_eq E).symm⟩
  · rw [painted_signature]
    exact ht.signed
  · rw [(groupAt p.kind p.sign).native.matched.signature,painted_signature]
    exact hz
  · rw [GoodParameter.targetOrbit]
    exact hs

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : (groupAt p.kind p.sign).G →* (X →L[ℂ] X)} {v : MarkedCycle}

theorem graded_origin (h : (paintCycles p).has t v) [Nontrivial X]
    (F : Layers (groupAt p.kind p.sign).V X)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F) :
    Moment.point (0 : Module.End ℂ (groupAt p.kind p.sign).V) ∈
      Module.support (Poly (groupAt p.kind p.sign).V) F.Gr := by
  have a := h.1.2.1
  have := a.group
  have := a.poly
  have := a.separated
  have hd := Fock.dense_alg g a.strong a.average
  apply level_support
  by_contra! hz
  have e : Fock.alg F = ⊥ := by simp [Fock.alg,hz]
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  have hu := hd x
  apply hx
  simpa [e] using hu

variable (hc : HasColumns (0 : Module.End ℂ (groupAt p.kind p.sign).V) (SquareRoot.orbit p))
include hc

theorem zero_orbit_points (h : (paintCycles p).has t v) [Nontrivial X] :
    Meets p t := by
  obtain ⟨F,g,_⟩ := h.1.2.2
  refine ⟨F,g,fun j hj ↦ ?_⟩
  have e := predicted_points p j hj
  have z := GoodFibre.zero (S := diagramStage p rfl) hc ⟨j,e⟩
  change (paintedRanks p).matrix j = 0 at z
  rw [z]
  exact ⟨e,graded_origin p h F g⟩

theorem zero_orbit_cycle (h : (paintCycles p).has t v) (e : v ≤ p.cycle) [Nontrivial X] :
    v = p.cycle :=
  (meets_iff p h e).mp (zero_orbit_points p hc h)

end BMSZ.Theory.Paper.Howe
