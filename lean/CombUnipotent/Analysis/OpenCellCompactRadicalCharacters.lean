import CombUnipotent.Analysis.OpenCellCompactRadicalIdentity

/-! # Every radical element has a lift killed by all scalar characters -/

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
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
variable (R : Diagonal Y P T a b)
variable (C : Stabilizers Y i₁ j₁) (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
  (hf : W.Full)

/-- Normality under the small Levi and faithfulness on the unipotent
radical. Neither condition is imposed on the full covering group. -/
structure FaithfulRadical (Q : Gram.Parabolic m η j) (B : H →* (D →L[ℝ] D)) : Prop where
  normal : ∀ r ∈ Q.R, ∀ n ∈ Q.N, r*n*r⁻¹ ∈ Q.N
  faithful : Set.InjOn B Q.N

omit [FiniteDimensional ℝ D] in
theorem FaithfulRadical.conjugate (h : FaithfulRadical Q B) (r s : S) (hs : η s ∈ Q.N) :
    η (r*s*r⁻¹) ∈ Q.N := by
  obtain ⟨u,hu,z,hz,hz'⟩ := (Q.subgroup _).mp ⟨r,rfl⟩
  rw [map_mul,map_mul,map_inv,hz']
  have ht := h.normal u hu _ (Q.N.mul_mem (Q.N.mul_mem hz hs) (Q.N.inv_mem hz))
  rw [mul_inv_rev]
  simpa only [mul_assoc] using ht

theorem character_conjugate (χ : S →* ℂ) (r s : S) : χ (r*s*r⁻¹) = χ s := by
  rw [map_mul,map_mul,mul_comm (χ r),mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem character_lift (χ : S →* ℂ) (p q s : S) :
    χ (s*(p*s*p⁻¹)^3*((q*s*q⁻¹)*s^3)⁻¹) = 1 := by
  have he : χ (s*(p*s*p⁻¹)^3) = χ ((q*s*q⁻¹)*s^3) := by
    rw [map_mul χ s,map_pow,character_conjugate,map_mul χ (q*s*q⁻¹),character_conjugate,map_pow]
  rw [map_mul χ (s*_ ^ 3),he,← map_mul,mul_inv_cancel,map_one]

include R C hk hf hd hs in
theorem radical_lift (hN : FaithfulRadical Q B) (n : H) (hn : n ∈ Q.N) :
    ∃ u : S, η u = n ∧ ∀ χ : S →* ℂ, χ u = 1 := by
  obtain ⟨s,h⟩ := (Q.subgroup _).mpr ⟨1,Q.R.one_mem,n,hn,(one_mul _).symm⟩
  subst n
  obtain ⟨p,hp⟩ := W.torus_lift M hd hs R C hk hf (t := 2) (by norm_num)
  obtain ⟨q,hq⟩ := W.torus_lift M hd hs R C hk hf (t := 3) (by norm_num)
  have he : η ((p*s*p⁻¹)^3) = η ((q*s*q⁻¹)*s^3) := by
    apply hN.faithful _ _ (W.dilation_identity M hd hs R hp hq hn)
    · rw [map_pow]
      exact Q.N.pow_mem (hN.conjugate p s hn) _
    · rw [map_mul η (q*s*q⁻¹),map_pow]
      exact Q.N.mul_mem (hN.conjugate q s hn) (Q.N.pow_mem hn _)
  refine ⟨s*(p*s*p⁻¹)^3*((q*s*q⁻¹)*s^3)⁻¹,?_,fun χ ↦ character_lift χ p q s⟩
  rw [map_mul,map_inv,map_mul η s,he,mul_inv_cancel_right]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
