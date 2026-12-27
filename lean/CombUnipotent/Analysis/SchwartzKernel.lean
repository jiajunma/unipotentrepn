import CombUnipotent.Analysis.SchwartzShuffle

/-! # A continuous inverse on the whole scalar Schwartz space -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel OpenCell.Frechet FourierTransform
open scoped InnerProductSpace
attribute [local instance] schwartz_poly CompletedTensor.polynormable
  CompletedTensor.first_countable

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

abbrev Tensor (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := CompletedTensor 𝓢(X,ℂ) 𝓢(Y,ℂ)

def pieces (g : 𝓢(X,ℂ)) (h : 𝓢(Y,ℂ)) (z : SumSpace X Y × SumSpace X Y) :=
  pureTensor (packet g (xpart z)) (packet h (ypart z))

theorem poly_pieces (g : 𝓢(X,ℂ)) (h : 𝓢(Y,ℂ)) : Polynomial (pieces g h) := by
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap
  let P := (ContinuousLinearMap.fst ℝ X Y).comp E
  let Q := (ContinuousLinearMap.snd ℝ X Y).comp E
  exact ((packet_poly g).precomp (P.prodMap P)).product
    ((packet_poly h).precomp (Q.prodMap Q))

def reconstruct (g : 𝓢(X,ℂ)) (h : 𝓢(Y,ℂ)) : 𝓢(SumSpace X Y,ℂ) →L[ℂ] Tensor X Y :=
  (poly_pieces g h).synthesis (box g h)

variable (g : 𝓢(X,ℂ)) (h : 𝓢(Y,ℂ)) (hg : (∫ x, g x * g x) = 1) (hh : (∫ y, h y * h y) = 1)
include hg hh

theorem expand_reconstruct (f : 𝓢(SumSpace X Y,ℂ)) :
    forward (reconstruct g h f) = f := by
  apply Polynomial.dual_ext
  intro L
  have he := ((poly_pieces g h).applied (box g h) f (L.comp forward)).2
  refine he.trans (Eq.trans ?_ (recover_linear (box g h) f (box_unit g h hg hh) L).symm)
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [packet_box]
  rfl

theorem reconstruct_box (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) :
    reconstruct g h (box u v) = pureTensor u v := by
  apply Polynomial.dual_ext
  intro L
  obtain ⟨hi,he⟩ := (poly_pieces g h).applied (box g h) (box u v) L
  simp only [amplitude_box] at hi he
  let F (z : (X × X) × Y × Y) := amplitude g u z.1 * amplitude h v z.2 *
    L (pureTensor (packet g z.1) (packet h z.2))
  refine he.trans ((phase_integral (F := F) hi).trans ?_)
  let left : 𝓢(X,ℂ) →L[ℂ] Tensor X Y :=
    ⟨CompletedTensor.pure.flip v,continuous_pureTensor.comp (continuous_id.prodMk continuous_const)⟩
  refine Eq.trans ?_ (recover_linear g u hg (L.comp left)).symm
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  let right : 𝓢(Y,ℂ) →L[ℂ] Tensor X Y :=
    ⟨CompletedTensor.pure (packet g a),continuous_pureTensor.comp
      (continuous_const.prodMk continuous_id)⟩
  change _ = amplitude g u a * (L.comp right) v
  rw [recover_linear h v hh (L.comp right),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  exact mul_assoc _ _ _

theorem reconstruct_expand (t : Tensor X Y) :
    reconstruct g h (forward t) = t := by
  refine CompletedTensor.induct (P := fun z ↦ reconstruct g h (forward z) = z) t
    (isClosed_eq ((reconstruct g h).continuous.comp forward.continuous) continuous_id)
    (reconstruct_box g h hg hh) ?_
  intro u v hu hv
  rw [map_add,map_add,hu,hv]

def kernelEquiv (hg : (∫ x, g x * g x) = 1) (hh : (∫ y, h y * h y) = 1) :
    Tensor X Y ≃L[ℂ] 𝓢(SumSpace X Y,ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap forward (reconstruct g h)
    (ContinuousLinearMap.ext (expand_reconstruct g h hg hh))
    (ContinuousLinearMap.ext (reconstruct_expand g h hg hh))

end BMSZ.Analysis.Heisenberg.Kernel
