import CombUnipotent.Theory.GoodParameterScalar

/-! # Recovering the analytic induction from the actual group parameters -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

namespace Catalog

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)
  (r : M.Registered D) (p : Pairs M)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  {d : Components (b.charts r) (M.representatives r.stable)}

/-- The line reading at the origin, before imposing the character
according to the real form. -/
structure Origin (D : LocalData) (S : Stage) where
  tests : OrbitFrame S
  registered : tests ∈ D.orbitFrames S
  read : ∀ {Y : Smooth S} (v : Line Y), v.Correct →
    S.cycles.has Y.π (originCycle S.sig.kind S.signs)

/-- The remaining geometric input is local at each row. The real form,
the choice of orbit, the initial representations and the central
ideal have already been determined. -/
structure Local (b : Catalog D M) (r : M.Registered D) (p : Pairs M)
    (a : SmoothCategory (M.representatives r.stable) (b.charts r))
    (d : Components (b.charts r) (M.representatives r.stable)) : Prop where
  constants : b.Constants
  actions : ∀ k, b.stage k ∈ D.cycleStages
  origin : ∀ {xs : DualPart} (t : Paint xs), (b.stages.obj t).sig.dim ≤ 1 →
    Nonempty (Origin D (b.stages.obj t))
  tiny : ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)), (b.stages.obj t).sig.dim ≤ 1 →
    ∀ X : Smooth (b.stages.obj t.tail), Result X → Nonempty (Theta (b.stages.obj t) X x)
  doubled : ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj t).sig.dim),
    Nonempty (Doubled D (M.tensors r.stable) (b.coordinates r p) (a.continuous_neg d) t hd)

namespace Local
variable {b r p a} (l : b.Local r p a d)
include l

theorem scope : (b.charts r).models ⊆ D.cycleStages := by
  rintro _ ⟨k,rfl⟩
  exact l.actions k

theorem families : Families D (M.tensors r.stable) (b.coordinates r p) (a.continuous_neg d) where
  covers t := b.covers t
  cycles t := b.cycles t
  scalar t h := by
    obtain ⟨u⟩ := l.origin t h
    refine ⟨⟨u.tests,u.registered,⟨b.covers t,?_⟩,b.scalar l.constants t h,u.read⟩⟩
    rw [← u.tests.paint (b.stages.labels t)]
    exact b.cycles t
  seed := b.seed r a
  small := l.tiny
  large := l.doubled

end Local

end Catalog

end BMSZ.Theory.GoodParameter
