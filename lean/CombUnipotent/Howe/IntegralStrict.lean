import CombUnipotent.Howe.IntegralLaws

/-!
# The transpose on integral classes and preservation of injections

On the right radical quotients the transpose is the tensor map
of the source transpose multiplied by the change of measure.
An injective source map gives an open surjection on the two
smooth duals, so the completed tensor test still detects a class.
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

theorem integralMap_transpose (w : CompletedTensor F.Y.V (Model Q.dim)) :
    D.pairing.transpose F.pairing (D.integralMap F f hf) (D.integralMap_intertwines F f hf)
      (F.matrix.form.flip.ker.mkQ w) =
      ((haarScalarFactor n m : ℝ) : ℂ) •
        D.matrix.form.flip.ker.mkQ (Q.tensorMap (D.paired.transpose F.paired f hf) w) := by
  apply Contragredient.dual_separates _ D.pairing
  intro x
  obtain ⟨z,rfl⟩ := D.matrix.form.ker.mkQ_surjective x
  refine (D.pairing.transpose_pair F.pairing _ (D.integralMap_intertwines F f hf)
    (D.matrix.form.ker.mkQ z) (F.matrix.form.flip.ker.mkQ w)).trans ?_
  change F.matrix.form (Q.tensorMap f z) w = Pairing.reduce D.matrix.form
    (D.matrix.form.ker.mkQ z) (((haarScalarFactor n m : ℝ) : ℂ) • _)
  rw [map_smul,D.move_integral F f hf]
  exact (Complex.coe_smul _ _).symm

theorem integralMap_injective (hi : Function.Injective f) :
    Function.Injective (D.integralMap F f hf) := by
  have := F.paired.right.poly
  have := F.paired.right.count
  obtain ⟨_,ht⟩ := Q.tensorMap_open _ (D.paired.transpose_onto F.paired f hf hi)
    (D.paired.transpose_open F.paired f hf hi)
  have := A.native.localG
  have hr : (0:ℝ) < (haarScalarFactor n m : ℝ) :=
    NNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure _ _)
  let c : ℂ := (haarScalarFactor n m : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  apply (D.pairing.transpose_surjective_iff F.pairing _ (D.integralMap_intertwines F f hf)).mp
  intro x
  obtain ⟨z,hz⟩ := D.matrix.form.flip.ker.mkQ_surjective (c⁻¹ • x)
  obtain ⟨w,rfl⟩ := ht z
  refine ⟨F.matrix.form.flip.ker.mkQ w,(D.integralMap_transpose F f hf w).trans ?_⟩
  exact (congrArg (c • ·) hz).trans (smul_inv_smul₀ hc x)

theorem integralMap_bijective (h : Function.Bijective f) :
    Function.Bijective (D.integralMap F f hf) :=
  ⟨D.integralMap_injective F f hf h.1,(D.integralMap_surjective F f hf h.2).2⟩

end IntegralModel
end BMSZ.Howe.SmoothTower
