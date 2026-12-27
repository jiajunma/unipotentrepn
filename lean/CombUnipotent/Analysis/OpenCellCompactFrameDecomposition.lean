import CombUnipotent.Analysis.OpenCellCompactFrameSplit

/-! # Constructing the middle summand and the null flag -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}

open Polar.Lie Classification
open OpenCell.Compact.Wallach

/-- The middle space and a null half of its split complement. -/
structure NativeDecomposition (A U : ClassicalGroup) (r : ℕ) where
  j : A.V →ₗ[ℂ] U.V
  metric : ∀ x y, U.space.h (j x) (j y) = A.space.h x y
  form : ∀ x y, U.space.B (j x) (j y) = A.space.B x y
  real : ∀ x, U.space.J (j x) = j (A.space.J x)
  flag : Submodule ℂ U.V
  rank : Module.finrank ℂ flag = r
  stable : ∀ z ∈ flag, U.space.J z ∈ flag
  null : ∀ z ∈ flag, ∀ w ∈ flag, U.space.B z w = 0
  orth : ∀ z ∈ flag, ∀ x, U.space.h z (j x) = 0

namespace NativeDecomposition

variable {s : Signature} {r : ℕ}
open ActualMargins
variable (h : Split s A.sig U.sig r)

include h in
theorem exists_decomposition : Nonempty (NativeDecomposition A U r) := by
  obtain ⟨t,X,hX,hp,hq,hc,he,hd⟩ := exists_complement h
  let D := direct A.space X.space he hd
  have hs : D.gradingSignature = U.space.gradingSignature := by
    rw [direct_signature,A.native.matched.signature,hX.signature,U.native.matched.signature,
      h.left,h.right,hp,hq]
  have e₁ : D.ε = U.space.ε := by
    change A.space.ε = U.space.ε
    rw [A.native.matched.eps,U.native.matched.eps]
    simp only [Polar.Lie.sign,Polar.Lie.diagonal,h.src,h.tgt]
  have e₂ : D.d = U.space.d := by
    change A.space.d = U.space.d
    rw [A.native.matched.d,U.native.matched.d]
    simp only [grading,h.src,h.tgt]
  obtain ⟨e,hJ,hL,hB⟩ := classify D U.space hs e₁ e₂
  have hm (x y) : U.space.h (e x) (e y) =
      A.space.h x.1 y.1 + X.space.h x.2 y.2 := by
    rw [← direct_h A.space X.space he hd]
    change U.space.B (U.space.L (e x)) (U.space.J (e y)) = D.B (D.L x) (D.J y)
    rw [← hL,← hJ,hB]
  let P := plus hX.seed
  let f : P →ₗ[ℂ] U.V := e.toLinearMap.comp ((LinearMap.inr ℂ A.V X.V).comp P.subtype)
  have hi : Function.Injective f := by
    intro z w hz
    exact Subtype.ext (congrArg Prod.snd (e.injective hz))
  refine ⟨⟨e.toLinearMap.comp (LinearMap.inl ..),?_,?_,?_,f.range,
    (LinearMap.finrank_range_of_inj hi).trans ((dim_plus hX.seed).trans hc),?_,?_,?_⟩⟩
  · intro x y
    change U.space.h (e (x,0)) (e (y,0)) = _
    rw [hm]
    simp [ClassicalSpace.h]
  · intro x y
    change U.space.B (e (x,0)) (e (y,0)) = _
    rw [hB]
    simp [D,direct_B]
  · intro x
    change U.space.J (e (x,0)) = e (A.space.J x,0)
    rw [← hJ]
    change e (A.space.J x,X.space.J 0) = _
    rw [map_zero]
  · rintro _ ⟨z,rfl⟩
    refine ⟨⟨X.space.J z,J_stable hX.seed z.prop⟩,?_⟩
    change e (0,X.space.J z) = U.space.J (e (0,z))
    rw [← hJ]
    change _ = e (A.space.J 0,X.space.J z)
    rw [map_zero]
  · rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    change U.space.B (e (0,z)) (e (0,w)) = _
    rw [hB]
    simp [D,direct_B,Wallach.null hX.seed z.prop w.prop]
  · rintro _ ⟨z,rfl⟩ x
    change U.space.h (e (0,z)) (e (x,0)) = _
    rw [hm]
    simp [ClassicalSpace.h]

end NativeDecomposition
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
