import CombUnipotent.Analysis.OpenCellGeometryKernelGramParabolic

/-! # Constructing the block and flag data of Lemma 7.6 from (7.9) and (7.10) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {G H S X : Type*} [Group G] [Group H] [Group S] [Group X]
  {ι : G →* H} {η : S →* H} {κ : X →* H}
variable {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
variable {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Parabolic ι η κ}

/-- U and Z represent the realifications of the defining V₁ and X₀ in V₂.
All inner products here refer to the auxiliary positive definite metric. -/
structure Witt (Q : Parabolic ι η κ) (A : G →* (U →L[ℝ] U)) (B : H →* (D →L[ℝ] D))
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  j : U →ₗᵢ[ℝ] D
  l : Z →ₗᵢ[ℝ] D
  orth : ∀ z u, ⟪l z,j u⟫_ℝ = 0
  J : U ≃L[ℝ] U
  form : ∀ g x y, ⟪A g x,J (A g y)⟫_ℝ = ⟪x,J y⟫_ℝ
  middle : ∀ g u, B (ι g) (j u) = j (A g u)
  split : ∀ g v, (∀ u, ⟪v,j u⟫_ℝ = 0) → B (ι g) v = v
  small : ∀ r ∈ Q.R, ∀ u, B r (j u) = j u
  stable : ∀ r ∈ Q.R, ∀ z, ∃ w, B r (l z) = l w
  trivial : ∀ n ∈ Q.N, ∀ u, ∃ z, B n (j u) = j u + l z
  radical : ∀ n ∈ Q.N, ∀ z, B n (l z) = l z
  compact : ∀ k v, ‖B (κ k) v‖ ≤ ‖v‖

namespace Witt
variable (Y : Witt Q A B Z)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem translate (s) (u : U) : ∃ z, B (η s) (Y.j u) = Y.j u + Y.l z := by
  obtain ⟨r,hr,n,hn,hs⟩ := (Q.subgroup _).mp ⟨s,rfl⟩
  obtain ⟨z,hz⟩ := Y.trivial n hn u
  obtain ⟨w,hw⟩ := Y.stable r hr z
  refine ⟨w,?_⟩
  rw [hs,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hz,map_add,
    Y.small r hr,hw]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem invariant (s) (z : Z) : ∃ w, B (η s) (Y.l z) = Y.l w := by
  obtain ⟨r,hr,n,hn,hs⟩ := (Q.subgroup _).mp ⟨s,rfl⟩
  rw [hs,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,Y.radical n hn]
  exact Y.stable r hr z

open ContinuousLinearMap

omit [FiniteDimensional ℝ Z] in
theorem complement (v : D) (u : U) :
    ⟪v - Y.j (adjoint Y.j.toContinuousLinearMap v),Y.j u⟫_ℝ = 0 := by
  rw [inner_sub_left,Y.j.inner_map_map,adjoint_inner_left]
  exact sub_self _

def blocks : Blocks A B ι η where
  j := Y.j.toContinuousLinearMap
  p := adjoint Y.j.toContinuousLinearMap
  retract := left_inverse Y.j
  J := transpose Y.J
  adjoint := inverse_eq A Y.J Y.form
  block g := by
    ext v
    let u := adjoint Y.j.toContinuousLinearMap v
    change B (ι g) v = Y.j (A g u) + (v - Y.j u)
    have h : B (ι g) (v - Y.j u) = v - Y.j u := Y.split g _ (Y.complement v)
    rw [map_sub,Y.middle] at h
    exact (sub_eq_iff_eq_add'.mp h)
  middle s u := by
    obtain ⟨z,hz⟩ := Y.translate s u
    change adjoint Y.j.toContinuousLinearMap (B (η s) (Y.j u)) = u
    rw [hz,map_add,left_inverse,adjoint_zero Y.j (Y.orth z),add_zero]

def flag : Flag Y.blocks Z where
  l := Y.l.toContinuousLinearMap
  inj := Y.l.injective
  kernel z := adjoint_zero Y.j (Y.orth z)
  perpendicular := Y.orth
  stable := Y.invariant
  trivial := Y.translate

end Witt
end Gram
end BMSZ.Analysis.OpenCell.Induction
