import CombUnipotent.Theory.LocalRows
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint

/-! # The weak cycle on the prescribed open points of a registered stage -/

noncomputable section
namespace BMSZ.Theory
open DualPart Orbit Counting
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S : Stage} {xs ys : DualPart}

/-- In type B the choice of the last sign does not change the dual
nilpotent orbit. This includes the two empty paintings. -/
theorem GoodParameter.targetOrbit (p : Paint xs) :
    SquareRoot.orbit p = bvCols xs (root p.kind) := by
  cases p with
  | plain τ _ _ _ =>
    change bvCols xs τ.γ = bvCols xs (root (ordinary τ.γ))
    cases τ.γ <;> rfl
  | symp | orth => rfl

theorem OrbitFrame.paint (u : OrbitFrame S) {p : Paint xs} (s : p.Realizes S) :
    SquareRoot.orbit p = u.orbit := by
  rw [GoodParameter.targetOrbit,OrbitFrame.orbit,s.rows,s.kind]

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable (d : S.toClassicalGroup.CoverData) (e : S.cycles = lines d ys)

include e in
/-- For every dimension, strong continuity gives covariance of the
derivatives along the lifted matrix directions. The rank formula
then holds on every good filtration of the same representation. -/
theorem GoodPrimitive.weak {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle} (h : S.cycles.has t v)
    (F : Layers S.V X) (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑t) F) :
    (Cycle.orbitRanks S.space ys).reads F.Gr (MYD.forget v) := by
  rw [e] at h
  have := h.1.2.1.group
  have := h.1.2.1.poly
  have := h.1.2.1.separated
  have := Moment.separating (X := X)
  exact PolynomialImage.weak_read f (FamilyBounds.Weak.real_shared d)
    (S.native.paths_linear d.finite) (FamilyBounds.Weak.adjoint d h.1.1)
    ((index S.toClassicalGroup ys).forgets (shared_normal _)) h.1.2

theorem OrbitFrame.reading (u : OrbitFrame S) (h : S.cycles = lines d u.orbit) :
    u.Reads := by
  intro X _ _ _ t v hv F hg
  exact GoodPrimitive.weak d h hv F hg

end BMSZ.Theory
