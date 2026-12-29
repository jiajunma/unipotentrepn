import CombUnipotent.Howe.ProjectionGenerators

/-!
# The smooth action and the compact-finite module use the same center

The matrix comparison intertwines the enveloping algebra actions
after any continuous equivariant map. A scalar equation therefore
holds in the algebraic annihilator whenever the map is injective.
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

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator Theory.GoodOscillator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} (d : S.CoverData)
open ClassicalSpace ClassicalSpace.PolarOrbit Theory.GoodIntegral.Generation
open Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {E F X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [PolynormableSpace ℂ F] [SeparatingDual ℂ F]
  {σ : S.G →* (E →L[ℂ] E)} {π : S.G →* (F →L[ℂ] F)}
  {s : Cover (ClassicalLift.Points S) S.space} {M : HC s X} {j : X →ₗ[ℂ] E}
  (r : RealizesFinite d σ M j)
  (w : WeakAction (S := S) π) (q : E →L[ℂ] F) (e : ∀ g x, q (σ g x) = π g (q x))

include r e
variable (hs : ClassicalCover s)
  (hp : ∀ k : S.native.K, s.rep (ClassicalLift.compactLift d.standard.line k) =
    (S.native.defining.data.rep k.val).val)
  (hc : PolynomialImage.RealMatrix s (ClassicalLift.compactLift d.standard.line))
include hs hp hc

theorem compare_envelope (u : algebraAt d) (x : X) :
    q (j (M.fibre.d (toMatrix d u) x)) =
    WeakAction.enveloping d w u (q (j x)) := by
  have h : u ∈ Algebra.adjoin ℂ (Set.range (generators d).i) := by
    rw [(generators d).span]
    trivial
  induction h using Algebra.adjoin_induction generalizing x with
  | mem u hu =>
    obtain ⟨Y,rfl⟩ := hu
    rw [toMatrix_axis,M.generator]
    change _ = extend (WeakAction.lie d w) (inclusion _ (tangentMatrix d Y)) _
    rw [extend_inclusion]
    exact compare_generator d r w q e hs hp hc Y x
  | algebraMap c =>
    rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
    change q (j (c • x)) = c • q (j x)
    rw [map_smul,map_smul]
  | add u v _ _ h k =>
    rw [map_add,map_add,map_add,LinearMap.add_apply]
    exact (map_add j _ _ |> congrArg q).trans ((map_add q _ _).trans (congrArg₂ (· + ·) (h x) (k x)))
  | mul u v _ _ h k =>
    rw [map_mul,map_mul,map_mul,mul_apply_eq_comp]
    exact (h (M.fibre.d (toMatrix d v) x)).trans (congrArg (WeakAction.enveloping d w u) (k x))

theorem central_matrix (i : Function.Injective q) {Z : Type} (z : centerAt d Z)
    (ys : DualPart) (h : Infinitesimal (WeakAction.enveloping d w) z.incl (z.character ys))
    (k : Z) :
    toMatrix d (z.incl k) - algebraMap ℂ _ (z.character ys k) ∈ M.fibre.ann := by
  apply Annihilator.mem.mpr
  intro x
  rw [map_sub,AlgHom.commutes,LinearMap.sub_apply,sub_eq_zero]
  apply r.injective
  apply i
  refine (compare_envelope d r w q e hs hp hc (z.incl k) x).trans ?_
  rw [h]
  change z.character ys k • q (j x) = q (j (z.character ys k • x))
  exact (map_smul (q.toLinearMap.comp j) (z.character ys k) x).symm

end BMSZ.Theory.Paper.Howe
