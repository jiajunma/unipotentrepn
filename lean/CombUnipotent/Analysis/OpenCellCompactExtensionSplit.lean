import CombUnipotent.Analysis.OpenCellCompactExtensionCoefficients

/-! # An infinitesimal local factorization at the identity -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace H] [TopologicalSpace J] [IsTopologicalGroup J] [IsTopologicalGroup H]
  {F : Type*} {W : F → H → ℂ}

/-- A local splitting at the identity, specified only to first order.
The derivatives may be extended linearly off the Lie algebra arbitrarily. -/
structure Splitting (b : H →* J) (c : P →* ℂ) (T : J →* ((U × D) →L[ℝ] (U × D)))
    (B : H →* (D →L[ℝ] D)) where
  left : J → P
  right : J → H
  factor : ∀ᶠ t in 𝓝 1, t = (left t : J) * b (right t)
  left_one : left 1 = 1
  right_one : right 1 = 1
  cont : ContinuousAt right 1
  α : ((U × D) →L[ℝ] (U × D)) →ₗ[ℝ] ℂ
  β : ((U × D) →L[ℝ] (U × D)) →ₗ[ℝ] (D →L[ℝ] D)
  derivative : ∀ (γ : ℝ → J) Y, γ 0 = 1 → ContinuousAt γ 0 → HasDerivAt (T ∘ γ) Y 0 →
    HasDerivAt (fun t ↦ c (left (γ t))) (α Y) 0 ∧
    HasDerivAt (fun t ↦ B (right (γ t))) (β Y) 0 ∧
    HasDerivAt (fun t ↦ B (right (γ t))⁻¹) (-(β Y)) 0

/-- Real differential of the orbit map for the given scalar section. -/
def Derived (B : H →* (D →L[ℝ] D)) (W : F → H → ℂ) : Prop :=
  ∀ x, ∃ L : H → (D →L[ℝ] D) →ₗ[ℝ] ℂ, (∀ Y, ∃ z, ∀ h, L h Y = W z h) ∧
    ∀ h (γ : ℝ → H) Y, γ 0 = 1 → ContinuousAt γ 0 → HasDerivAt (B ∘ γ) Y 0 →
      HasDerivAt (fun t ↦ W x (h*γ t)) (L h Y) 0

def generators (B : H →* (D →L[ℝ] D)) : Set (H → ℂ) :=
  {f | ∃ L : ((D →L[ℝ] D) × (D →L[ℝ] D)) →ₗ[ℝ] ℂ, f = L ∘ graph B}

omit [FiniteDimensional ℝ D] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem graph_algebraic (B : H →* (D →L[ℝ] D)) :
    Algebraic (generators B) (graph B) := fun L ↦ Poly.generator ⟨L,rfl⟩

omit [FiniteDimensional ℝ D] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem direct (B : H →* (D →L[ℝ] D)) : Algebraic (generators B) B :=
  (graph_algebraic B).map (LinearMap.fst _ _ _)

omit [FiniteDimensional ℝ D] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem inverse (B : H →* (D →L[ℝ] D)) :
    Algebraic (generators B) (fun h ↦ B h⁻¹) :=
  (graph_algebraic B).map (LinearMap.snd _ _ _)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
  [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem block (M : Diagonal Y P T a b) (f : H → H)
    (h : Algebraic (generators B) (B ∘ f)) :
    Algebraic (generators B) (fun x ↦ T (b (f x))) := by
  have e (x) : T (b (f x)) = ((1 : U →L[ℝ] U).prodMap (B (f x))) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    exact M.right _ _ _
  simp_rw [e]
  exact ((Algebraic.const _ (1 : U →L[ℝ] U)).pair h).map
    (ContinuousLinearMap.prodMapL ℝ U U D D).toLinearMap

omit [FiniteDimensional ℝ Z] [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace H] [IsTopologicalGroup H] in
theorem conjugate (M : Diagonal Y P T a b) (Y₀ : (U × D) →L[ℝ] (U × D)) :
    Algebraic (generators B) (fun x ↦ T (b x) * Y₀ * T (b x)⁻¹) := by
  simp only [← map_inv b]
  exact ((block M id (direct B)).mul (Algebraic.const _ Y₀)).mul
    (block M Inv.inv (inverse B))

end Extension
end Compact
end BMSZ.Analysis.OpenCell
