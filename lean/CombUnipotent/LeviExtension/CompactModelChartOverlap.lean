import CombUnipotent.Analysis.OpenCellInductionPicture

/-! # Both chart covariance laws and the compact type test -/

namespace BMSZ.Theory.LeviExtension
open BMSZ.Analysis.OpenCell.Induction

variable {G H E F W : Type} [Group G] [Group H]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    {π : G →* (E →L[ℂ] E)} {M : Model H H F W 1 π}
    [TopologicalSpace H] {K : Subgroup H} (P : Picture M K)

theorem chart_overlap
    (hb : ∀ k, P.base k = (k : H))
    {S : Type} [Group S] (ι : G →* H) (η : S →* H) (θ : S → ℂ)
    (hl : ∀ (w : fixed M.δ) g y, M.fib.ev (ι g * y) w.val = π g (M.fib.ev y w.val))
    (hs : ∀ (w : fixed M.δ) s y, M.fib.ev (η s * y) w.val = θ s • M.fib.ev y w.val)
    (w : fixed M.δ) (g : G) (s : S)
    (k : K) (e : ι g * η s = (k : H)) (x : K) :
  P.ev (k*x) w = θ s • π g (P.ev x w) := by
  change M.fib.ev (P.base (k * x)) w.val =
    θ s • π g (M.fib.ev (P.base x) w.val)
  rw [hb (k * x), hb x, Subgroup.coe_mul, ← e, mul_assoc,
    hl w g (η s * (x : H)), hs w s (x : H), map_smul]

theorem chart_overlap_inverse
    (hb : ∀ k, P.base k = (k : H))
    {S : Type} [Group S] (ι : G →* H) (η : S →* H) (θ : S → ℂ)
    (hl : ∀ (w : fixed M.δ) g y, M.fib.ev (ι g * y) w.val = π g (M.fib.ev y w.val))
    (hs : ∀ (w : fixed M.δ) s y, M.fib.ev (η s * y) w.val = θ s • M.fib.ev y w.val)
    (w : fixed M.δ) (g : G) (s : S)
    (k : K) (e : ι g * η s = (k : H)) (x : K) :
  P.ev (x*k)⁻¹ w = θ s⁻¹ • π g⁻¹ (P.ev x⁻¹ w) := by
  rw [mul_inv_rev]
  change M.fib.ev (P.base (k⁻¹ * x⁻¹)) w.val =
    θ s⁻¹ • π g⁻¹ (M.fib.ev (P.base x⁻¹) w.val)
  rw [hb (k⁻¹ * x⁻¹), hb x⁻¹]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← e, mul_inv_rev, ← map_inv, ← map_inv, mul_assoc, hs, hl]

theorem chart_overlap_kernel
    {S : Type} [Group S] (ι : G →* H) (η : S →* H) (θ : S → ℂ)
    (hl : ∀ (w : fixed M.δ) g y, M.fib.ev (ι g * y) w.val = π g (M.fib.ev y w.val))
    (hs : ∀ (w : fixed M.δ) s y, M.fib.ev (η s * y) w.val = θ s • M.fib.ev y w.val)
    (w : fixed M.δ) (g : G) (s : S)
    (e : ι g * η s = 1) (x : K) :
  θ s • π g (P.ev x w) = P.ev x w := by
  have h := hl w g (η s * P.base x)
  rw [← mul_assoc, e, one_mul, hs, map_smul] at h
  exact h.symm

theorem chart_at_one
    (hr : ∀ (w : fixed M.δ) (k l : K), P.ev k (M.target l w) = P.ev (k*l) w)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : K →* (V →ₗ[ℂ] V)) (f : V →ₗ[ℂ] fixed M.δ)
    (hf : ∀ k v, f (T k v) = M.target k (f v))
    (v : V) (k : K) :
  P.ev 1 (f (T k v)) = P.ev k (f v) := by
  rw [hf, hr, one_mul]

theorem chart_at_one_eq
    (hr : ∀ (w : fixed M.δ) (k l : K), P.ev k (M.target l w) = P.ev (k*l) w)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : K →* (V →ₗ[ℂ] V)) (f : V →ₗ[ℂ] fixed M.δ)
    (hf : ∀ k v, f (T k v) = M.target k (f v))
    (u : V →ₗ[ℂ] fixed M.δ) (hu : ∀ k v, u (T k v) = M.target k (u v))
    (he : ∀ v, P.ev 1 (f v) = P.ev 1 (u v)) :
  f = u := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply P.detect
  intro k
  change P.ev k (f v - u v) = 0
  rw [map_sub, sub_eq_zero]
  simpa [hf, hu, hr] using he (T k v)

theorem chart_type_of_values
    (hr : ∀ (w : fixed M.δ) (k l : K), P.ev k (M.target l w) = P.ev (k*l) w)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : K →* (V →ₗ[ℂ] V)) (f : V →ₗ[ℂ] fixed M.δ)
    (p : V →ₗ[ℂ] E) (hp : ∀ k v, P.ev k (f v) = p (T k v)) :
  ∀ (k : K) v, f (T k v) = M.target k (f v) := by
  intro k v
  apply sub_eq_zero.mp
  apply P.detect
  intro l
  change P.ev l (f (T k v) - M.target k (f v)) = 0
  rw [map_sub, hr, hp, hp, map_mul]
  exact sub_eq_zero.mpr rfl

end BMSZ.Theory.LeviExtension
