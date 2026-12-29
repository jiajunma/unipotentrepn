import CombUnipotent.CountingProof.SplitStandard
import CombUnipotent.Unitary.HermitianRatio

/-! # Adjoint endomorphisms for an arbitrary regular Hermitian form

Use the basis dual to the second argument from `Moment.dual_frame`,
as in `Isometry.compares`. Positivity is not required.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit BMSZ.TypeA.Induction
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (X : UnitaryData V)

theorem exists_adjoint (a : End ℂ V) :
    ∃ d : End ℂ V, ∀ x y, X.form.B (d x) y = X.form.B x (a y) := by
  let b := Module.finBasis ℂ V
  have hz : Adjoint X.form 0 := ⟨X.regular, fun x y ↦ by simp⟩
  obtain ⟨w, hw⟩ := Moment.dual_frame X.form hz b
  let d := ∑ i, (X.form.left (a (b i))).smulRight (w i)
  refine ⟨d, fun x y ↦ ?_⟩
  let l : V →ₗ⋆[ℂ] ℂ :=
    ⟨⟨X.form.B (d x), X.form.add_right _⟩, fun _ _ ↦ X.form.smul_right _ _ _⟩
  let r : V →ₗ⋆[ℂ] ℂ := ⟨⟨fun z ↦ X.form.B x (a z), by
    intro u v
    rw [map_add, X.form.add_right]⟩, by
      intro c z
      change X.form.B x (a (c • z)) = conj c * X.form.B x (a z)
      rw [map_smul, X.form.smul_right]⟩
  suffices l = r from DFunLike.congr_fun this y
  apply b.ext
  intro j
  change X.form.left (b j) (d x) = X.form.B x (a (b j))
  unfold d
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [LinearMap.smulRight_apply, Hermitian.left, hw]
  intro i _ h
  simp [LinearMap.smulRight_apply, Hermitian.left, hw, Ne.symm h]

def adj (a : End ℂ V) : End ℂ V := Classical.choose (exists_adjoint X a)

theorem adj_apply (a : End ℂ V) (x y : V) :
    X.form.B (adj X a x) y = X.form.B x (a y) :=
  Classical.choose_spec (exists_adjoint X a) x y

theorem adj_ext {a b : End ℂ V} (h : ∀ x y, X.form.B (a x) y = X.form.B (b x) y) :
    a = b := LinearMap.ext fun x ↦ Isometry.ext_left X.regular (h x)

theorem adj_add (a b : End ℂ V) : adj X (a + b) = adj X a + adj X b := by
  apply adj_ext X
  intro x y
  rw [adj_apply, LinearMap.add_apply, X.form.add_right, LinearMap.add_apply,
    X.form.add, adj_apply, adj_apply]

theorem adj_smul (c : ℂ) (a : End ℂ V) : adj X (c • a) = conj c • adj X a := by
  apply adj_ext X
  intro x y
  rw [adj_apply, LinearMap.smul_apply, X.form.smul_right, LinearMap.smul_apply,
    X.form.smul, adj_apply]

theorem adj_mul (a b : End ℂ V) : adj X (a * b) = adj X b * adj X a := by
  apply adj_ext X
  intro x y
  rw [adj_apply, Module.End.mul_apply, Module.End.mul_apply, adj_apply, adj_apply]

theorem adj_square (a : End ℂ V) : adj X (adj X a) = a := by
  apply adj_ext X
  intro x y
  rw [adj_apply, ← X.form.herm, adj_apply, X.form.herm]

def adjoint : End ℂ V →ₗ⋆[ℂ] End ℂ V where
  toFun := adj X
  map_add' := adj_add X
  map_smul' := adj_smul X

end BMSZ.Counting.Symmetric.Marked.Cartan
