import CombUnipotent.Analysis.NativeRallisBlockRank

/-! # The null flag and the middle summand at unrestricted rank -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Theory RootDensity
open scoped Classical

variable {A U R : ClassicalGroup} {κ : ℕ}

open Symplectic Symplectic.Two BMSZ.Analysis.Positive Positive.ClassicalRoots RadialPolynomial
open Polar.Lie Classification OpenCell OpenCell.Compact OpenCell.Compact.Wallach

variable (h : FlagRank A.sig U.sig κ)

include h in
theorem complement :
    ∃ (t : Signature) (X : Defining.{0} t (fun _ : Unit ↦ 0)), Matched X.space t ∧
      t.p = κ ∧ t.q = κ ∧ t.copies*t.rank = κ ∧
      A.space.ε = X.space.ε ∧ A.space.d = X.space.d := by
  let k := if A.sig.kind = .B then Kind.D else A.sig.kind
  have hr := h.even
  have hv : RootDensity.Valid k κ κ := by
    cases e : A.sig.kind <;> simp [k,e,RootDensity.Valid] at hr ⊢ <;> omega
  let t : Signature := ⟨k,κ,κ,hv⟩
  have ht : t.copies * t.rank = κ ∧ Polar.Lie.sign t = Polar.Lie.sign A.sig ∧
      grading t = grading A.sig := by
    cases e : A.sig.kind <;>
      simp [t,k,e,Signature.copies,Signature.rank,Polar.Lie.sign,Polar.Lie.diagonal,grading]
        at hr ⊢ <;> omega
  obtain ⟨X,hX⟩ := passive_exists t
  exact ⟨t,X,hX,rfl,rfl,ht.1,A.native.matched.eps.trans (hX.eps.trans ht.2.1).symm,
    A.native.matched.d.trans (hX.d.trans ht.2.2).symm⟩

include h in
theorem exists_decomposition : Nonempty (NativeDecomposition A U κ) := by
  obtain ⟨t,X,hX,hp,hq,hc,he,hd⟩ := complement h
  let D := direct A.space X.space he hd
  have hs : D.gradingSignature = U.space.gradingSignature := by
    rw [direct_signature,A.native.matched.signature,hX.signature,U.native.matched.signature,
      h.left,h.right,hp,hq]
  have e₁ : D.ε = U.space.ε := by
    change A.space.ε = U.space.ε
    rw [A.native.matched.eps,U.native.matched.eps]
    cases e : U.sig.kind <;> simp [Polar.Lie.sign,Polar.Lie.diagonal,h.kind,e]
  have e₂ : D.d = U.space.d := by
    change A.space.d = U.space.d
    rw [A.native.matched.d,U.native.matched.d]
    simp only [grading,h.kind]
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

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
