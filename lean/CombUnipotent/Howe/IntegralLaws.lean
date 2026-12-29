import CombUnipotent.Howe.IntegralInduced

/-!
# Composition and linearity on the integral quotients

The laws follow from the corresponding identities before taking
the radical, by surjectivity of the canonical projection.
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

theorem integralMap_ext {u v : D.left.V →L[ℂ] F.left.V}
    (h : ∀ x y, u (D.matrix.form.ker.mkQ (pureTensor x y)) =
      v (D.matrix.form.ker.mkQ (pureTensor x y))) : u = v := by
  have e : u.comp D.matrix.form.ker.mkQL = v.comp D.matrix.form.ker.mkQL :=
    CompletedTensor.ext _ _ h
  ext z
  obtain ⟨w,rfl⟩ := D.matrix.form.ker.mkQ_surjective z
  exact DFunLike.congr_fun e w

theorem integralMap_id :
    D.integralMap D (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl) =
      ContinuousLinearMap.id ℂ _ := by
  symm
  apply integralMap_unique
  intro z
  erw [Q.fullMap_id (operators X)]
  rfl

theorem integralMap_zero :
    D.integralMap F 0 (fun g _ ↦ (map_zero (Z.act g)).symm) = 0 := by
  symm
  apply integralMap_unique
  intro z
  erw [Q.fullMap_zero (operators X) (operators Z)]
  exact (map_zero F.projection).symm

theorem integralMap_comp {U : Action A.G} {r : Measure A.G} [r.IsHaarMeasure]
    (K : IntegralModel Q U r) (g : Z.V →L[ℂ] U.V) (hg : Z.Intertwines U g)
    (h : X.Intertwines U (g.comp f)) :
    D.integralMap K (g.comp f) h = (F.integralMap K g hg).comp (D.integralMap F f hf) := by
  symm
  apply integralMap_unique
  intro z
  rw [ContinuousLinearMap.comp_apply,integralMap_projection,integralMap_projection]
  erw [Q.fullMap_comp (π := operators X) (σ := operators Z) (τ := operators U) f hf g hg]
  rfl

theorem integralMap_add (g : X.V →L[ℂ] Z.V) (hg : X.Intertwines Z g)
    (h : X.Intertwines Z (f + g)) :
    D.integralMap F (f + g) h = D.integralMap F f hf + D.integralMap F g hg := by
  symm
  apply integralMap_unique
  intro z
  change D.integralMap F f hf (D.projection z) + D.integralMap F g hg (D.projection z) = _
  rw [integralMap_projection,integralMap_projection]
  erw [Q.fullMap_add (π := operators X) (σ := operators Z) f hf g hg]
  exact (map_add F.projection _ _).symm

theorem integralMap_smul (c : ℂ) (h : X.Intertwines Z (c • f)) :
    D.integralMap F (c • f) h = c • D.integralMap F f hf := by
  symm
  apply integralMap_unique
  intro z
  change c • D.integralMap F f hf (D.projection z) = _
  rw [integralMap_projection]
  erw [Q.fullMap_smul (π := operators X) (σ := operators Z) f hf c]
  exact (map_smul F.projection c _).symm

end IntegralModel
end BMSZ.Howe.SmoothTower
