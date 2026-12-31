import CombUnipotent.Analysis.SchwartzReconstruction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Separation of Fourier packets under orthogonal direct sums -/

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

abbrev SumSpace (X Y : Type) := WithLp 2 (X × Y)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
def forward : CompletedTensor 𝓢(X,ℂ) 𝓢(Y,ℂ) →L[ℂ] 𝓢(SumSpace X Y,ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y)).comp expand

def box (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) := forward (pureTensor u v)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem box_apply (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) (x : SumSpace X Y) :
    box u v x = u x.ofLp.1 * v x.ofLp.2 := by
  rw [box,forward,ContinuousLinearMap.comp_apply,expand_pure]
  rfl

theorem split_integral (f : X → ℂ) (g : Y → ℂ) :
    (∫ t : SumSpace X Y, f t.ofLp.1 * g t.ofLp.2) = (∫ x, f x) * ∫ y, g y := by
  rw [(WithLp.volume_preserving_ofLp X Y).integral_comp
    (MeasurableEquiv.toLp 2 (X × Y)).symm.measurableEmbedding
      (fun p ↦ f p.1 * g p.2),Measure.volume_eq_prod, integral_prod_mul]

theorem box_unit (g : 𝓢(X,ℂ)) (h : 𝓢(Y,ℂ))
    (hg : (∫ x, g x * g x) = 1) (hh : (∫ y, h y * h y) = 1) :
    (∫ x, box g h x * box g h x) = 1 := by
  simp_rw [box_apply,mul_mul_mul_comm (g _) (h _) (g _) (h _)]
  rw [split_integral (fun x ↦ g x * g x) (fun y ↦ h y * h y),hg,hh,one_mul]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem phase_box (w x : SumSpace X Y) :
    OpenCell.Kernel.phase w x =
      OpenCell.Kernel.phase w.ofLp.1 x.ofLp.1 * OpenCell.Kernel.phase w.ofLp.2 x.ofLp.2 := by
  unfold OpenCell.Kernel.phase
  rw [WithLp.prod_inner_apply,AddChar.map_add_eq_mul,Circle.coe_mul]

def xpart (p : SumSpace X Y × SumSpace X Y) : X × X := (p.1.ofLp.1,p.2.ofLp.1)
def ypart (p : SumSpace X Y × SumSpace X Y) : Y × Y := (p.1.ofLp.2,p.2.ofLp.2)

theorem packet_box (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) (p : SumSpace X Y × SumSpace X Y) :
    packet (box u v) p = box (packet u (xpart p)) (packet v (ypart p)) := by
  ext x
  simp only [box_apply,packet_apply,phase_box,xpart,ypart,WithLp.ofLp_sub,Prod.fst_sub,
    Prod.snd_sub]
  ring

theorem fourier_box (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) (p : SumSpace X Y) :
    𝓕 (box u v) p = 𝓕 u p.ofLp.1 * 𝓕 v p.ofLp.2 := by
  simp only [← SchwartzMap.fourier_coe,Real.fourier_eq,box_apply,Circle.smul_def,smul_eq_mul]
  rw [← split_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [WithLp.prod_inner_apply,neg_add,AddChar.map_add_eq_mul,Circle.coe_mul]
  ring

theorem amplitude_box (g u : 𝓢(X,ℂ)) (h v : 𝓢(Y,ℂ)) (p : SumSpace X Y × SumSpace X Y) :
    amplitude (box g h) (box u v) p =
      amplitude g u (xpart p) * amplitude h v (ypart p) := by
  have he : window (box g h) (box u v) p.1 =
      box (window g u p.1.ofLp.1) (window h v p.1.ofLp.2) := by
    ext x
    simp only [window_apply,box_apply,WithLp.ofLp_sub,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [amplitude,he,fourier_box]
  rfl

end BMSZ.Analysis.Heisenberg.Kernel
