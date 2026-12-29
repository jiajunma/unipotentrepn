import CombUnipotent.Homogeneous.RatioDescent

/-! # Coordinate algebras of products of sets of points -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

/-- A coordinate ring in its reduced realization on a set of points. -/
abbrev CoordAlg (K X : Type*) [Field K] := Subalgebra K (X → K)

variable (A : CoordAlg K X) (B : CoordAlg K Y)

def evalAt (x : X) : A →ₐ[K] K := (Pi.evalAlgHom K (fun _ : X ↦ K) x).comp A.val

theorem evalAt_apply (x : X) (a : A) : evalAt A x a = a.val x := rfl

/-- The coordinates include all points of the spectrum with values in K. -/
def AllPoints : Prop := Function.Surjective (evalAt A)

/-- The coordinate functions distinguish the given points. -/
def Separates : Prop := Function.Injective (evalAt A)

def tensorEval : A ⊗[K] B →ₐ[K] (X × Y → K) :=
  AlgHom.pi (fun t ↦ pairEval (evalAt A t.1) (evalAt B t.2))

def productRing : CoordAlg K (X × Y) := (tensorEval A B).range

theorem tensor_at (t : A ⊗[K] B) (x : X) (y : Y) :
    tensorEval A B t (x,y) = pairEval (evalAt A x) (evalAt B y) t := rfl

theorem tensor_simple (a : A) (b : B) (x : X) (y : Y) :
    tensorEval A B (a ⊗ₜ[K] b) (x,y) = a.val x * b.val y :=
  pair_tmul _ _ _ _

theorem product_mem (f : X × Y → K) :
    f ∈ productRing A B ↔ ∃ t : A ⊗[K] B, ∀ x y,
      pairEval (evalAt A x) (evalAt B y) t = f (x,y) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,fun _ _ ↦ rfl⟩
  · rintro ⟨t,h⟩
    exact ⟨t,funext fun z ↦ h _ _⟩

theorem product_finite [Algebra.FiniteType K A] [Algebra.FiniteType K B] :
    Algebra.FiniteType K (productRing A B) := by
  have : Algebra.FiniteType K (A ⊗[K] B) := finite_pair
  exact Algebra.FiniteType.of_surjective _ (tensorEval A B).rangeRestrict_surjective

end BMSZ.Homogeneous
