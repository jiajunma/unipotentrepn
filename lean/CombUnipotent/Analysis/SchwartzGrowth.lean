import CombUnipotent.Analysis.SchwartzPackets
import CombUnipotent.Analysis.TensorQuotientSpace

/-! # Products and linear changes of variables for polynomially bounded families -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel

variable {D X F U : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {A : D → F} {B : D → U}

namespace Polynomial

theorem precomp (h : Polynomial A) (L : X →L[ℝ] D) : Polynomial (A ∘ L) := by
  refine ⟨h.continuous.comp L.continuous,fun p hp ↦ ?_⟩
  obtain ⟨k,C,hC,hb⟩ := h.bound p hp
  refine ⟨k,C * (1+‖L‖)^k,by positivity,fun x ↦ ?_⟩
  have hl : wt (L x) ≤ (1 + ‖L‖) * wt x := by
    unfold wt; nlinarith [L.le_opNorm x, norm_nonneg L,norm_nonneg x]
  refine (hb (L x)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos _).le hl k) hC

omit [NormedSpace ℝ D] in
theorem image (h : Polynomial A) (L : F →L[ℂ] U) : Polynomial (L ∘ A) :=
  ⟨L.continuous.comp h.continuous,fun p hp ↦ h.bound (p.comp L.toLinearMap)
    (hp.comp L.continuous)⟩

omit [NormedSpace ℝ D] in
theorem product [IsTopologicalAddGroup F] [IsTopologicalAddGroup U]
    (h : Polynomial A) (g : Polynomial B) :
    Polynomial (fun x ↦ pureTensor (A x) (B x)) := by
  refine ⟨continuous_pureTensor.comp (h.continuous.prodMk g.continuous),fun r hr ↦ ?_⟩
  obtain ⟨p,q,hpq⟩ := Projective.completed_product_bound hr
  obtain ⟨k,C,hC,hb⟩ := h.bound p.val p.property
  obtain ⟨m,N,hN,he⟩ := g.bound q.val q.property
  refine ⟨k+m,C*N,mul_nonneg hC hN,fun x ↦ ?_⟩
  refine (hpq _ _).trans ((mul_le_mul (hb x) (he x) (apply_nonneg _ _)
    (mul_nonneg hC (pow_nonneg (wt_pos _).le _))).trans_eq ?_)
  rw [pow_add]; ring

end Polynomial

end BMSZ.Analysis.Heisenberg.Kernel
