import CombUnipotent.Homogeneous.PairEvaluation
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # A polynomial in two sets of coordinates has separated columns -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable {ι X : Type*} [Fintype ι] (T : Matrix ι ι (B ⊗[K] B))

/-- Evaluate the gluing matrix at a pair of lifts. -/
def evaluated (x y : B →ₐ[K] R) : Matrix ι ι R := T.map (pairEval x y)

omit [Fintype ι] in
theorem eval_comp (x y : B →ₐ[K] R) (φ : R →ₐ[K] L) :
    (evaluated T x y).map φ = evaluated T (φ.comp x) (φ.comp y) := by
  change (T.map (pairEval x y)).map φ = _
  rw [Matrix.map_map]
  change T.map (φ.comp (pairEval x y)) = _
  rw [pair_comp]
  rfl

/-- Combine all entries of a given column into one finite family of
products with a vector as first factor. -/
theorem split_column (j : ι) :
    ∃ (m : ℕ) (b : Fin m → ι → B) (c : Fin m → B),
      ∀ i, T i j = ∑ k, b k i ⊗ₜ[K] c k := by
  choose n u v h using (fun i ↦ TensorProduct.exists_sum_tmul_eq (T i j))
  let S := Σ i, Fin (n i)
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let b : S → ι → B := fun s i ↦ if s.1 = i then u s.1 s.2 else 0
  let c : S → B := fun s ↦ v s.1 s.2
  refine ⟨_,b ∘ e,c ∘ e,fun i ↦ ?_⟩
  have he := Equiv.sum_comp e (fun s ↦ b s i ⊗ₜ[K] c s)
  refine Eq.trans ?_ he.symm
  rw [Fintype.sum_sigma,h i]
  symm
  rw [Finset.sum_eq_single i]
  · simp [b,c]
  · intro r _ hr
    simp [b,hr]
  · simp

theorem separated (φ : X → B →ₐ[K] L) :
    SeparatedColumns φ (fun x y ↦ evaluated T (φ x) (φ y)) := by
  intro j
  obtain ⟨m,b,c,h⟩ := split_column T j
  refine ⟨m,b,c,fun y ↦ ?_⟩
  funext x i
  rw [mixture_apply]
  change _ = pairEval (φ x) (φ y) (T i j)
  rw [h i,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pair_tmul,mul_comm]

end BMSZ.Homogeneous
