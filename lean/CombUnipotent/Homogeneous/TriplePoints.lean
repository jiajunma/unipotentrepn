import CombUnipotent.Homogeneous.TensorColumns

/-! # Shared coordinates for three lifts over one geometric point -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]

/-- Factor three points through one finite tensor power so that a
specialization can be performed on the three simultaneously. -/
theorem triple_points (x y z : B →ₐ[K] L) :
    ∃ (a b c : B →ₐ[K] (B ⊗[K] B) ⊗[K] B) (φ : (B ⊗[K] B) ⊗[K] B →ₐ[K] L),
      φ.comp a = x ∧ φ.comp b = y ∧ φ.comp c = z := by
  let i : B ⊗[K] B →ₐ[K] (B ⊗[K] B) ⊗[K] B := Algebra.TensorProduct.includeLeft
  refine ⟨i.comp Algebra.TensorProduct.includeLeft,i.comp Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeRight,pairEval (pairEval x y) z,?_,?_,pair_right _ _⟩
  · unfold i
    rw [← AlgHom.comp_assoc,pair_left,pair_left]
  · unfold i
    rw [← AlgHom.comp_assoc,pair_left,pair_right]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (π : A →ₐ[K] B) (T : Matrix ι ι (B ⊗[K] B))

/-- The pointwise normalized cocycle equations, imposed only along the
fibres of the given map on points. -/
def PointCocycle (E : Type*) [Field E] [Algebra K E] : Prop :=
  (∀ x : B →ₐ[K] E, evaluated T x x = 1) ∧
  ∀ x y z : B →ₐ[K] E, (∀ a, x (π a) = y (π a)) → (∀ a, y (π a) = z (π a)) →
    evaluated T x y * evaluated T y z = evaluated T x z

end BMSZ.Homogeneous
