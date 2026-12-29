import CombUnipotent.Howe.IntegralTranspose

/-!
# Induced maps of the smooth integral quotients

The projection from the full lift is natural for arbitrary
specified duals, matrix integrals and Haar measures.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open MeasureTheory.Measure
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel Q Z n)
  (f : X.V →L[ℂ] Z.V) (hf : X.Intertwines Z f)

include hf in
theorem maps_radical :
    D.matrix.form.ker ≤ F.matrix.form.ker.comap (Q.tensorMap f).toLinearMap := by
  intro z hz
  change F.matrix.form (Q.tensorMap f z) = 0
  ext w
  rw [D.move_integral F f hf,show D.matrix.form z = 0 from hz]
  simp

def integralMap : D.left.V →L[ℂ] F.left.V :=
  D.matrix.form.ker.liftQL (F.matrix.form.ker.mkQL.comp (Q.tensorMap f))
    (fun _ hz ↦ (Submodule.Quotient.mk_eq_zero _).mpr (D.maps_radical F f hf hz))

theorem integralMap_class (z : CompletedTensor X.V (Model Q.dim)) :
    D.integralMap F f hf (D.matrix.form.ker.mkQ z) =
      F.matrix.form.ker.mkQ (Q.tensorMap f z) := rfl

theorem integralMap_pure (x : X.V) (u : Model Q.dim) :
    D.integralMap F f hf (D.matrix.form.ker.mkQ (pureTensor x u)) =
      F.matrix.form.ker.mkQ (pureTensor (f x) u) := by
  rw [integralMap_class,Q.tensorMap_pure]

theorem integralMap_projection (z : LiftSpace Q.ω (operators X)) :
    D.integralMap F f hf (D.projection z) =
      F.projection (Q.fullMap (π := operators X) (σ := operators Z) f hf z) := by
  obtain ⟨w,rfl⟩ := (differences Q.ω (operators X)).mkQ_surjective z
  exact (congrArg (D.integralMap F f hf) (D.projection_class w)).trans
    (F.projection_class (Q.tensorMap f w)).symm

theorem integralMap_intertwines : D.left.Intertwines F.left (D.integralMap F f hf) := by
  intro g v
  obtain ⟨z,rfl⟩ := D.projection_onto v
  refine (congrArg (D.integralMap F f hf) (D.projection_equivariant g z).symm).trans ?_
  refine (D.integralMap_projection F f hf _).trans ?_
  have e := Q.fullMap_equivariant (π := operators X) (σ := operators Z) f hf g z
  exact (congrArg F.projection e).trans ((F.projection_equivariant g _).trans
    (congrArg (F.left.act g) (D.integralMap_projection F f hf z).symm))

theorem integralMap_unique (L : D.left.V →L[ℂ] F.left.V)
    (h : ∀ z, L (D.projection z) =
      F.projection (Q.fullMap (π := operators X) (σ := operators Z) f hf z)) :
    L = D.integralMap F f hf := by
  ext v
  obtain ⟨z,rfl⟩ := D.projection_onto v
  exact (h z).trans (D.integralMap_projection F f hf z).symm

theorem integralMap_closed : IsClosed (Set.range (D.integralMap F f hf)) :=
  closed_image Q.target D.smooth.toSmoothModerate F.smooth _ (D.integralMap_intertwines F f hf)

theorem integralMap_surjective (hs : Function.Surjective f) :
    IsOpenMap (D.integralMap F f hf) ∧ Function.Surjective (D.integralMap F f hf) := by
  obtain ⟨ho,hu⟩ := Q.fullMap_surjective (π := operators X) (σ := operators Z) f hf D.paired.left F.paired.left hs
  refine ⟨IsOpenMap.of_comp D.projection.continuous D.projection_onto ?_,fun w ↦ ?_⟩
  · have e : D.integralMap F f hf ∘ D.projection =
        F.projection ∘ Q.fullMap (π := operators X) (σ := operators Z) f hf :=
      funext (D.integralMap_projection F f hf)
    rw [e]
    exact F.projection_open.comp ho
  obtain ⟨z,rfl⟩ := F.projection_onto w
  obtain ⟨y,rfl⟩ := hu z
  exact ⟨D.projection y,D.integralMap_projection F f hf y⟩

end IntegralModel
end BMSZ.Howe.SmoothTower
