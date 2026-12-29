import CombUnipotent.Howe.HilbertRiesz

/-!
# Transfer of the dual realization to continuous functionals

No uniform bound on a central operator is needed. Use the original
pairing and its given growth cost to control both the translates
and infinitesimal changes of the new norm.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open Analysis.StarExact.Decay Theory.GoodSobolev
open Theta Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {S : ClassicalGroup} {d : S.CoverData}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (V →L[ℂ] V)} {B : Pairing E V}
  (b : Contragredient d π σ B) {j : E →L[ℂ] Q}
  (hi : Function.Injective j) (hd : DenseRange j) (hc : ExactCost π (normA j))

open Prescribed InnerProductSpace


attribute [local instance] dualHilbert

def linearDual (v : V →L⋆[ℂ] Q) : V →L[ℂ] StrongDual ℂ Q :=
  (toDual ℂ Q).toContinuousLinearEquiv.toContinuousLinearMap.comp v

omit [IsUniformAddGroup V] in
theorem linearDual_eq (v : V →L⋆[ℂ] Q) (y : V) :
    linearDual v y = toDual ℂ Q (v y) := rfl

omit [IsUniformAddGroup V] in
theorem linearDual_norm (v : V →L⋆[ℂ] Q) : normA (linearDual v) = normD v := by
  ext y
  exact (toDual ℂ Q).norm_map (v y)

theorem linearDual_injective : Function.Injective (linearDual (dual b hi hd hc)) :=
  (toDual ℂ Q).injective.comp (injective b hi hd hc)

theorem linearDual_dense : DenseRange (linearDual (dual b hi hd hc)) :=
  (toDual ℂ Q).surjective.denseRange.comp (dense b hi hd hc) (toDual ℂ Q).continuous

theorem linearDual_extends :
    Extends σ (linearDual (dual b hi hd hc)) (transpose (action hd hc)) := by
  intro g y
  rw [linearDual_eq,transpose_eq,adjoint_dual,linearDual_eq]

theorem linearDual_cost :
    ∃ r : Scale.Controlled σ, r.p = normA (linearDual (dual b hi hd hc)) := by
  rw [linearDual_norm]
  exact dual_controlled (form b hi hd hc) hd b.pairing hc

theorem linearDual_growth :
    LocalGrowth d σ (normA (linearDual (dual b hi hd hc))) := by
  rw [linearDual_norm]
  exact dual_growth (form b hi hd hc) hd b.pairing (local_of_exact d hc)

theorem linearDual_compact (k : S.native.K) (y : V) :
    normA (linearDual (dual b hi hd hc)) (σ k.val y) =
      normA (linearDual (dual b hi hd hc)) y := by
  rw [linearDual_norm]
  exact Moderate.dual_isometry b (form b hi hd hc) hd hc k y

include b hi in
theorem transpose_continuous :
    Continuous (fun u : S.G × StrongDual ℂ Q ↦ transpose (action hd hc) u.1 u.2) := by
  obtain ⟨r,hr⟩ := linearDual_cost b hi hd hc
  exact Extends.joint (linearDual_dense b hi hd hc) (linearDual_extends b hi hd hc)
    b.right.strong r hr

include b hi in
theorem inverse_continuous :
    Continuous (fun u : S.G × Q ↦ inverseAdjoint (action hd hc) u.1 u.2) := by
  have h := (toDual ℂ Q).symm.continuous.comp ((transpose_continuous b hi hd hc).comp
    (continuous_fst.prodMk ((toDual ℂ Q).continuous.comp continuous_snd)))
  simpa only [Function.comp_def,transpose_eq,LinearIsometryEquiv.symm_apply_apply] using h

end BMSZ.Howe.HilbertOrbit
