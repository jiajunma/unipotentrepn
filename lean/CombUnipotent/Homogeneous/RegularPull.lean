import CombUnipotent.Homogeneous.CoordinateProduct

/-! # Products and composition of polynomial maps -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

variable {A : CoordAlg K X} {B : CoordAlg K Y} {C : CoordAlg K Z}

/-- A map that pulls polynomial functions back to polynomial functions. -/
def RegularPull (A : CoordAlg K X) (B : CoordAlg K Y) (f : X → Y) : Prop :=
  ∀ ⦃p : Y → K⦄, p ∈ B → (fun x ↦ p (f x)) ∈ A

theorem constant_mem (A : CoordAlg K X) (k : K) : (fun _ : X ↦ k) ∈ A := by
  have h := A.algebraMap_mem k
  simpa only [show algebraMap K (X → K) k = (fun _ : X ↦ k) by
    funext; rw [Pi.algebraMap_apply]; rfl] using h

namespace RegularPull

theorem id (A : CoordAlg K X) : RegularPull A A (fun x ↦ x) := fun _ h ↦ h

theorem const (A : CoordAlg K X) (B : CoordAlg K Y) (y : Y) :
    RegularPull A B (fun _ ↦ y) := fun _ _ ↦ constant_mem A _

theorem comp {f : X → Y} {g : Y → Z} (hg : RegularPull B C g) (hf : RegularPull A B f) :
    RegularPull A C (fun x ↦ g (f x)) := fun _ h ↦ hf (hg h)

theorem pair {f : X → Y} {g : X → Z} (hf : RegularPull A B f) (hg : RegularPull A C g) :
    RegularPull A (productRing B C) (fun x ↦ (f x,g x)) := by
  rintro _ ⟨t,rfl⟩
  change (fun x ↦ tensorEval B C t (f x,g x)) ∈ A
  induction t using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [tensor_simple]
    exact A.mul_mem (hf b.property) (hg c.property)
  | add s t hs ht =>
    simp only [map_add,Pi.add_apply]
    exact A.add_mem hs ht

end RegularPull

end BMSZ.Homogeneous
