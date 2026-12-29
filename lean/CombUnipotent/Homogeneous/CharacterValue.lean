import CombUnipotent.Homogeneous.RegularQuotient

/-! # Values of functions at a character of a coordinate algebra -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {A : CoordAlg K X} {χ : A →ₐ[K] K} {f g : X → K} {a b : K}

/-- Evaluation at a character without first choosing a geometric point. -/
def HasValue (χ : A →ₐ[K] K) (f : X → K) (a : K) : Prop :=
  ∃ hf : f ∈ A, χ ⟨f,hf⟩ = a

namespace HasValue

theorem mem (hf : HasValue χ f a) : f ∈ A := hf.choose

theorem unique (hf : HasValue χ f a) (hg : HasValue χ f b) : a = b :=
  hf.choose_spec.symm.trans hg.choose_spec

theorem of_eq (hf : HasValue χ f a) (hg : HasValue χ g b) (h : ∀ x, f x = g x) : a = b :=
  hf.unique (by rwa [funext h])

theorem constant (χ : A →ₐ[K] K) (c : K) : HasValue χ (fun _ ↦ c) c := by
  refine ⟨constant_mem A c,?_⟩
  exact χ.commutes c

theorem add (hf : HasValue χ f a) (hg : HasValue χ g b) :
    HasValue χ (fun x ↦ f x + g x) (a+b) := by
  obtain ⟨hp,rfl⟩ := hf
  obtain ⟨hq,rfl⟩ := hg
  exact ⟨A.add_mem hp hq,map_add χ ⟨_,hp⟩ ⟨_,hq⟩⟩

theorem mul (hf : HasValue χ f a) (hg : HasValue χ g b) :
    HasValue χ (fun x ↦ f x * g x) (a*b) := by
  obtain ⟨hp,rfl⟩ := hf
  obtain ⟨hq,rfl⟩ := hg
  exact ⟨A.mul_mem hp hq,map_mul χ ⟨_,hp⟩ ⟨_,hq⟩⟩

theorem sum {ι : Type*} (s : Finset ι) (p : ι → X → K) (c : ι → K)
    (he : ∀ j, HasValue χ (p j) (c j)) :
    HasValue χ (fun x ↦ ∑ j ∈ s, p j x) (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _ _
  | @insert j s h ih =>
    simp only [Finset.sum_insert h]
    exact (he j).add ih

end HasValue

end BMSZ.Homogeneous
