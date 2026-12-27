import CombUnipotent.Analysis.OpenCellCompactPolarTransport

/-! # Transitivity of the compact matrix group and parabolic factorization -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
variable {l : E →ₗᵢ[ℝ] D} {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  {u : E →ₗ[ℝ] D}
variable (M : Hyperbolic.Space b)
    (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
    (hd : Module.finrank ℝ D = 2 * Module.finrank ℝ E)
    (hl : ∀ x y, M.form (l x) (l y) = 0)

variable {J K : Type*} [Group J] [Group K] {P : Subgroup J} {i : K →* J}
  {T : J → D →ₗ[ℝ] D} {L : Submodule ℝ D}

/-- Every orthogonal map in the classical matrix group is represented by
the compact subgroup. Finite covering kernels are permitted. -/
def Full (T : J → D →ₗ[ℝ] D) (i : K →* J) : Prop :=
  ∀ k : D ≃ₗᵢ[ℝ] D, (∀ m x, k (b m x) = b m (k x)) → (∀ x, k (M.R x) = M.R (k x)) →
    ∃ j : K, ∀ x, T (i j) x = k x

include hR in
theorem decompose (hL : Module.finrank ℝ D = 2 * Module.finrank ℝ L)
    (h₀ : ∀ x ∈ L, ∀ y ∈ L, M.form x y = 0)
    (ha : ∀ m, ∀ x ∈ L, b m x ∈ L)
    (h₁ : ∀ x, T 1 x = x) (hm : ∀ g h x, T (g*h) x = T g (T h x))
    (hp : ∀ g x y, M.form (T g x) (T g y) = M.form x y)
    (hc : ∀ m g x, T g (b m x) = b m (T g x))
    (hP : ∀ g, g ∈ P ↔ ∀ x ∈ L, T g x ∈ L)
    (hk : Full M T i) (g : J) : ∃ t : P, ∃ k, g = t * i k := by
  let A (m : I) : L →ₗ[ℝ] L := (b m).restrict (ha m)
  let u := (T g⁻¹).comp L.subtype
  have ht (x : D) : T g (T g⁻¹ x) = x := by rw [← hm,mul_inv_cancel,h₁]
  have hu : Function.Injective u := by
    intro x y he
    apply Subtype.ext
    exact (ht x).symm.trans ((congrArg (T g) he).trans (ht y))
  have hz (x y : L) : M.form (u x) (u y) = 0 :=
    (hp g⁻¹ x y).trans (h₀ _ x.prop _ y.prop)
  obtain ⟨k,hk',hb,hr⟩ := take_plane (l := L.subtypeₗᵢ) (a := A)
    M hR hL (fun x y ↦ h₀ _ x.prop _ y.prop)
    (fun _ _ ↦ rfl) (fun m x ↦ hc m g⁻¹ x) hu hz
  obtain ⟨s,hs⟩ := hk k hb hr
  have hs' : g * i s ∈ P := by
    apply (hP _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := hk' ⟨x,hx⟩
    change k x = T g⁻¹ y at hy
    rw [hm,hs,hy,ht]
    exact y.prop
  exact ⟨⟨_,hs'⟩,s⁻¹,by simp⟩

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
