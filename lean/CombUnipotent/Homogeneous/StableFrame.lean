import CombUnipotent.Homogeneous.OrbitVectors
import CombUnipotent.Homogeneous.SubspaceCocycle

/-! # Compatible frames in translates of a stabilizer subspace -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Subgroup G} {ρ : G →* Module.End K V} {P : Submodule K V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : (ι → K) →ₗ[K] V)
  (r : V →ₗ[K] (ι → K)) (hi : LinearMap.range i = P) (hr : ∀ c, r (i c) = c)
variable {A : CoordAlg K G} [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
include hi hr in
theorem Stable.cocycle (hp : Stable U ρ P) (h : GroupCoords B) (hρ : PolynomialAction B ρ) :
    CosetCocycle U B (restrictedMatrix i r ρ) :=
  ⟨restricted_poly i r h hρ,restricted_one i r hr ρ,
    fun x y z _ h' ↦ restricted_mul i r hi hr hp x y z h'⟩

omit [CharZero K] [IsAlgClosed K] in
include hi hr in
theorem Stable.column (hp : Stable U ρ P) {x y : G} (h : x⁻¹ * y ∈ U)
    (M N : Matrix ι ι K) (he : restrictedMatrix i r ρ x y * N = M) (j : ι) :
    ρ x (i (M.col j)) = ρ y (i (N.col j)) := by
  rw [← he,Matrix.col_mul_eq_mulVec_col,restricted_lift i r hi hr hp h,
    ← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left]

/-- Translate one fixed vector in the chosen subspace by a polynomial
coordinate column and then by the group action. -/
def movedColumn (ρ : G →* Module.End K V) (B : CoordAlg K G)
    (M : Matrix ι ι B) (j : ι) (x : G) : V :=
  ρ x (i ((M.map (evalAt B x)).col j))

omit [CharZero K] [IsAlgClosed K] [DecidableEq ι] in
theorem movedColumn_poly (hρ : PolynomialAction B ρ) (M : Matrix ι ι B) (j : ι) :
    PolynomialVector B (movedColumn i ρ B M j) := by
  apply PolynomialVector.apply (T := fun x ↦ (ρ x).comp i)
  · exact fun w ↦ hρ (i w)
  exact polynomial_column B M j

include hi hr in
theorem Stable.frame (hP : Stable U ρ P) (q : OrbitAlgebra U A B)
    (hρ : PolynomialAction B ρ) (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A) :
    ∃ a ∉ p.asIdeal, ∃ M : Matrix ι ι B,
      (∀ j x y, x⁻¹ * y ∈ U → movedColumn i ρ B M j x = movedColumn i ρ B M j y) ∧
      ∀ x, a.val x ≠ 0 → M.det.val x ≠ 0 := by
  obtain ⟨a,ha,M,hm,hd,_⟩ := q.frame (hP.cocycle i r hi hr q.group hρ) p hp
  exact ⟨a,ha,M,fun j x y h ↦ hP.column i r hi hr h _ _ (hm x y h) j,hd⟩

end BMSZ.Homogeneous
