import CombUnipotent.Homogeneous.FibreCocycle

/-! # Extracting a polynomial matrix and its change of frame law -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {ι μ : Type*} [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L]
variable {X : Type*} (φ : X → B →ₐ[K] L)
variable [Fintype ι] [DecidableEq ι] (D : X → X → Matrix ι ι L)

/-- Values at a lift of compatible polynomial sections. -/
def sectionValues (z : X) : Set (ι → L) :=
  {v | ∃ b : ι → B, values φ b ∈ compatible D ∧ values φ b z = v}

/-- A basis of polynomial values in one fibre gives a basis in every fibre. -/
theorem frame_from_span (hd : FibreCocycle D) (z : X)
    (hs : Submodule.span L (sectionValues φ D z) = ⊤) :
    ∃ U : Matrix ι ι B, (∀ x y, D x y * U.map (φ y) = U.map (φ x)) ∧
      ∀ x, (U.map (φ x)).det ≠ 0 := by
  obtain ⟨f,hf⟩ := extract_basis _ hs
  choose b hb he using (show ∀ j, ∃ b : ι → B, values φ b ∈ compatible D ∧
      values φ b z = f j from hf)
  let U := Matrix.of (fun i j ↦ b j i)
  have hu (x y : X) : D x y * U.map (φ y) = U.map (φ x) := by
    ext i j
    change (D x y * U.map (φ y)).col j i = _
    rw [Matrix.col_mul_eq_mulVec_col]
    exact congrFun (hb j x y) i
  refine ⟨U,hu,hd.frame_det (fun x ↦ U.map (φ x)) hu (z := z) ?_⟩
  exact det_of_basis _ f he

end BMSZ.Homogeneous
