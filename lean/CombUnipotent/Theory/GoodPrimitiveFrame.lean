import CombUnipotent.Theory.GoodPrimitiveSupport
import CombUnipotent.Analysis.IntegralCycleFamilyRecognition

/-! # Unconditional orbit tests for the small geometric frames -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)
  {ys : DualPart} (e : S.cycles = lines d ys)

/-- The same native paths and the same orbit as in the cycle assignment. -/
def frame (ys : DualPart) : OrbitFrame S :=
  ⟨_,S.native.paths d.finite,ys,Cycle.orbitRanks S.space ys⟩

include hd e in
theorem weak {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle} (h : S.cycles.has t v)
    (F : Layers S.V X) (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑t) F) :
    (Cycle.orbitRanks S.space ys).reads F.Gr (MYD.forget v) := by
  rw [e] at h
  have := h.1.2.1.group
  have := h.1.2.1.poly
  have := h.1.2.1.separated
  have := Moment.separating (X := X)
  exact PolynomialImage.weak_read f (FamilyBounds.Weak.real_shared d)
    (S.native.paths_linear d.finite) (covariance d hd t)
    ((index S.toClassicalGroup ys).forgets (shared_normal _)) h.1.2

variable {D : LocalData} [LocalAssumptions D]

include hd e in
theorem primitive (hc : HasColumns (0 : Module.End ℂ S.V) ys)
    (P : Central.Parameters D S) (ho : OrbitInput S.rows (root S.sig.kind))
    (ha : S.ideal = P.left) : (frame d ys).PrimitiveTheory where
  read h := weak d hd e h
  bk := by
    intro X _ _ _ t v δ h hn _ c hi
    rw [e] at h
    have := h.1.2.1.group
    have := h.1.2.1.poly
    have := h.1.2.1.separated
    have := Moment.separating (X := X)
    exact bk d hd c P ho ha hi
  vogan := by
    intro X _ _ _ t v δ h hn hi _ _
    rw [e] at h
    have := h.1.2.1.group
    have := h.1.2.1.poly
    have := h.1.2.1.separated
    exact vogan d hd t hi hc

end BMSZ.Theory.GoodPrimitive
