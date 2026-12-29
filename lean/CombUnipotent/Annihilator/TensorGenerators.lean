import CombUnipotent.Annihilator.CoproductLocal
import CombUnipotent.Annihilator.StringStability

/-! # Tensor generators from the product rule -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}

namespace Arrays

/-- A generating space in terms of the definition of finite generation. -/
def generatedSpan (N : Fibre D.U) (s : Finset N.V) : Submodule ℂ N.V :=
  Submodule.span ℂ {x | ∃ u v, v ∈ s ∧ N.d u v = x}

theorem generatedSpan_mem (s : Finset N.V) (x : N.V) (hx : x ∈ s) :
    x ∈ generatedSpan N s :=
  Submodule.subset_span ⟨1,x,hx,by simp⟩

theorem generatedSpan_stable (s : Finset N.V) (u : D.U) :
    generatedSpan N s ≤ (generatedSpan N s).comap (N.d u) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,x,hx,rfl⟩
  exact Submodule.subset_span ⟨u*a,x,hx,by rw [map_mul,mul_apply_eq_comp]⟩

variable (N) (W : Submodule ℂ (Fin n → N.V))

/-- Vectors which belong to the given span in every coordinate. -/
def fullCoordinates : Submodule ℂ N.V where
  carrier := {x | ∀ i, Pi.single i x ∈ W}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {x y} hx hy i ↦ by rw [Pi.single_add]; exact W.add_mem (hx i) (hy i)
  smul_mem' := fun c x hx i ↦ by
    have he : Pi.single i (c • x) = c • (Pi.single i x : Fin n → N.V) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      simp [h]
    rw [he]
    exact W.smul_mem _ (hx i)

theorem coords_mem (x : Fin n → N.V) (hx : ∀ i, x i ∈ fullCoordinates N W) : x ∈ W := by
  have he : ∑ i, Pi.single i (x i) = x := Finset.univ_sum_single x
  rw [← he]
  exact W.sum_mem fun i _ ↦ hx i i

variable (e : Basis (Fin n) ℂ M.V)
variable (hw : ∀ u : D.U, W ≤ W.comap ((tensor (diagonalAction e) N).d u))

include e hw in
theorem diagonal_stable (X : D.L) (x : N.V) (hx : x ∈ fullCoordinates N W) :
    N.d (D.gen X) x ∈ fullCoordinates N W := by
  intro i
  let d := (tensor (diagonalAction e) N).d (D.gen X)
  let y : Fin n → N.V := fun k ↦ e.coord k (M.d (D.gen X) (e i)) • x
  have hy : y ∈ W := coords_mem N W y fun k ↦ (fullCoordinates N W).smul_mem _ hx
  have he : Pi.single i (N.d (D.gen X) x) = d (Pi.single i x) - y := by
    funext k
    dsimp only [Pi.sub_apply,d,y]
    rw [diagonal_vector,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same,add_sub_cancel_right]
      by_cases h : k = i
      · subst k; simp
      simp [h]
    · intro b _ hn
      rw [Pi.single_eq_of_ne hn,smul_zero]
    · simp
  rw [he]
  exact W.sub_mem (hw (D.gen X) (hx i)) hy

include e hw in
theorem full_stable (u : D.U) : fullCoordinates N W ≤ (fullCoordinates N W).comap (N.d u) := by
  refine StringOperator.generated_stable N.d (Set.range D.gen)
    (enveloping_generated D.L) (fullCoordinates N W) ?_ u
  rintro _ ⟨X,rfl⟩
  exact diagonal_stable N W e hw X

end Arrays
end BMSZ.Counting.Continuation.AV
