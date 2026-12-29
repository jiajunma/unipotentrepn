import CombUnipotent.Analysis.OpenCellInductionPicture

/-! # Compact evaluation on the original right translation model -/

namespace BMSZ.Theory.LeviExtension
open BMSZ.Analysis.OpenCell.Induction

variable {G H E F W : Type} [Group G] [Group H]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    {π : G →* (E →L[ℂ] E)} {M : Model H H F W 1 π}

theorem chart_covariance
    (ι : G →* H) (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (w : fixed M.δ)
    (g : G) (y : H) :
  M.fib.ev (ι g * y) w.val = π g (M.fib.ev y w.val) := by
  have h := M.fib.action g (ι g * y) w.val
  rw [w.property g, hl, map_inv, inv_mul_cancel_left,
    MonoidHom.one_apply, one_smul] at h
  exact h

theorem chart_scalar
    {S : Type} [Group S] (η : S →* H) (θ : S → ℂ)
    (he : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (w : fixed M.δ)
    (s : S) (y : H) :
  M.fib.ev (η s * y) w.val = θ s • M.fib.ev y w.val := by
  simpa using (he w s (η s * y)).symm

theorem chart_translate
    [TopologicalSpace H] {K : Subgroup H} (P : Picture M K)
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (w : fixed M.δ)
    (k l : K) :
  P.ev k (M.target l w) = P.ev (k*l) w := by
  change M.fib.ev (P.base k) (M.R l w.val) = M.fib.ev (P.base (k * l)) w.val
  rw [M.rightW, hr]
  rw [hb k, hb (k * l), Subgroup.coe_mul]

theorem chart_separates
    [TopologicalSpace H] {K : Subgroup H} (P : Picture M K)
    (w v : fixed M.δ)
    (h : ∀ k, P.ev k w = P.ev k v) :
  w = v := by
  apply sub_eq_zero.mp
  apply P.detect (w - v)
  intro k
  change M.fib.ev (P.base k) (w.val - v.val) = 0
  rw [map_sub]
  have hk : M.fib.ev (P.base k) w.val = M.fib.ev (P.base k) v.val := h k
  rw [hk, sub_self]

theorem chart_kernel_value
    (ι : G →* H) (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (w : fixed M.δ)
    (g : G) (hg : ι g = 1) (y : H) :
  π g (M.fib.ev y w.val) = M.fib.ev y w.val := by
  have h := M.fib.action g y w.val
  rw [w.property g, hl, map_inv, hg, inv_one, one_mul, MonoidHom.one_apply, one_smul] at h
  exact h.symm

end BMSZ.Theory.LeviExtension
