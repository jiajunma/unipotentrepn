import CombUnipotent.Analysis.OpenCellCompactScalar

/-! # Equivariance and adjointness from the open-cell values -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {H F F' V X I U K G : Type*} [Group H] [Group G]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [TopologicalSpace X]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [AddCommGroup F'] [Module ℂ F'] [TopologicalSpace F']
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [MeasurableSpace K] [TopologicalSpace K] [CompactSpace K] {dk : Measure K}
  {pr : H → X} {P : Bundle pr I U}
  {τ : H → F' →L[ℂ] F'} {τ' : H → V →L[ℂ] V}
  {v : F → H → ℂ} {a : F →L[ℂ] F'} {l : F' →L[ℂ] C(K,ℂ)}
  {T : G → F' → F'} {m : G →* H} {χ : G →* ℂ}

/-- Values of full scalar sections on H. The agreement with the included
open-cell sections is tested pointwise, as is right translation. -/
structure Principal (v : F → H → ℂ) (a : F →L[ℂ] F') (l : F' →L[ℂ] C(K,ℂ))
    (P : Bundle pr I U) (τ : H → F' →L[ℂ] F') where
  value : F' → H → ℂ
  smooth : ∀ f, P.Smooth (value f)
  extension : ∀ f y, value (a f) y = v f y
  right : ∀ h f y, value (τ h f) y = value f (y*h)
  faithful : Function.Injective l

namespace Principal
variable (R : Principal v a l P τ)

omit [CompactSpace K] in
def restrict (h : ∀ᵐ k ∂dk, ∃ y c, ∀ f, l f k = c * R.value f y) :
    Restriction dk v a l P := ⟨R.value,R.smooth,h,R.extension⟩

variable [dk.IsOpenPosMeasure]
omit [CompactSpace K] in
theorem equivariant (h : ∀ᵐ k ∂dk, ∃ y c, ∀ f, l f k = c * R.value f y)
    {σ : H → F →L[ℂ] F}
    (he : ∀ g f y, v (σ g f) y = v f (y*g)) (g f) :
    a (σ g f) = τ g (a f) := by
  apply (R.restrict h).detects R.faithful
  intro y
  change R.value (a (σ g f)) y = R.value (τ g (a f)) y
  rw [R.extension,R.right,R.extension,he]

omit [CompactSpace K] in
theorem commute (h : ∀ᵐ k ∂dk, ∃ y c, ∀ f, l f k = c * R.value f y)
    (he : ∀ g x y, R.value (T g x) y = χ g * R.value x (m g⁻¹ * y))
    (g h' x) : T g (τ h' x) = τ h' (T g x) := by
  apply (R.restrict h).detects R.faithful
  intro y
  change R.value (T g (τ h' x)) y = R.value (τ h' (T g x)) y
  rw [he,R.right,R.right,he,mul_assoc]

end Principal

variable {S : G → Pairing F' V} {W : View dk S}

omit [CompactSpace K] [Group G] in
theorem adjoint_full
    (hT : ∀ g x k, W.left (T g x) k = W.ρ g k * W.left x ((W.action g).move k))
    (hc : ∀ g h x, T g (τ h x) = τ h (T g x))
    (ha : ∀ h x y, (∫ k, W.left (τ h x) k * W.dual y k ∂dk) =
      ∫ k, W.left x k * W.dual (τ' h⁻¹ y) k ∂dk)
    (h g x y) : S g (τ h x) y = S g x (τ' h⁻¹ y) := by
  have e (x y) : S g x y = ∫ k, W.left (T g x) k * W.dual y k ∂dk := by
    simp_rw [hT]
    exact W.formula g x y
  rw [e,e,hc,ha]
end Compact
end BMSZ.Analysis.OpenCell
