import CombUnipotent.Homogeneous.OrbitDenominator
import CombUnipotent.Homogeneous.PolynomialVector

/-! # Simultaneous descent of invariant polynomial vectors -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {A : CoordAlg K G} {D : CoordAlg K H} {U : Subgroup G} {W : Subgroup H}
variable [IsAlgClosed K] [CharZero K] {ι : Type*} [Finite ι]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Multiply all the vector coordinates by one base function before
descending them. The multiplier stays nonzero at some lift in the open. -/
theorem OrbitAlgebra.vector_multiplier (q : OrbitAlgebra U A B)
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
    {a : A} (ha : a ∉ p.asIdeal) (s : ι → G → V)
    (hs : ∀ j, PolynomialVector B (s j))
    (he : ∀ j x y, x⁻¹ * y ∈ U → s j x = s j y) :
    ∃ b : A, (∀ j, PolynomialVector A (fun x ↦ b.val x • s j x)) ∧
      ∃ x, b.val x ≠ 0 ∧ a.val x ≠ 0 := by
  let e := Module.finBasis K V
  let f := fun t : ι × Fin (Module.finrank K V) ↦ fun x ↦ e.equivFun (s t.1 x) t.2
  obtain ⟨b,hb,g,hg⟩ := q.multiplier p hp ha f
    (fun t ↦ hs t.1 ((LinearMap.proj t.2).comp e.equivFun.toLinearMap)) (by
      intro t x y h
      unfold f
      rw [he t.1 x y h])
  refine ⟨b,fun j ↦ PolynomialVector.coordinate e ?_,g,hg⟩
  intro k
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  exact hb (j,k)

omit [IsAlgClosed K] [CharZero K] [Group G] in
/-- Each evaluated column is polynomial in the group coordinates. -/
theorem polynomial_column (B : CoordAlg K G) (M : Matrix ι ι B) (j : ι) :
    PolynomialVector B (fun x ↦ (M.map (evalAt B x)).col j) := by
  let _ := Fintype.ofFinite ι
  apply PolynomialVector.coordinate (Pi.basisFun K ι)
  intro k
  change (fun x ↦ ((Pi.basisFun K ι).repr ((M.map (evalAt B x)).col j)) k) ∈ B
  simp only [Pi.basisFun_repr,Matrix.col_apply,Matrix.map_apply,evalAt_apply]
  exact (M k j).property

end BMSZ.Homogeneous
