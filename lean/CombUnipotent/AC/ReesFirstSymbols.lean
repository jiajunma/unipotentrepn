import CombUnipotent.AC.ReesFirstFinite
import CombUnipotent.AC.ReesFirstCentral
import CombUnipotent.AC.ReesPolynomialOperator
import CombUnipotent.AC.ReesSliceAlgebra
import CombUnipotent.AC.ReesCartanSplit
import CombUnipotent.AC.ReesCommutingResidues

/-! # The commutative first axis is finite over the slice with the surviving scalar
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine BMSZ.AC.Orbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {A M : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] (p q : End A M) (h : Commute p q)
    (a b : A) (ha : ∀ x, p x = a • x) (hb : ∀ x, q x = b • x)
    (D : Q.g →ₗ[ℂ] A)

include ha hb in
/-- The homogeneous bracket vanishes modulo the first parameter and
the compact symbols vanish on that quotient. The remaining variable
is retained in the finite-type coordinate presentation. -/
theorem first_symbols [Module.Finite (lieAlgebraPart a b D) M]
    (hl : ∀ x y, D x * D y - D y * D x = a * D (bracket x y))
    (hk : ∀ c : Q.k, ∀ x : M, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x ∈ p.range) :
    let L := firstSpace q p h.symm ℂ
    let τ := firstMap q p h.symm ℂ
    ∃ (μ : RingOf Q →ₐ[ℂ] firstAlgebra q p h.symm)
      (ν : Polynomial (RingOf Q) →ₐ[ℂ] firstAlgebra q p h.symm),
      (∀ l, μ (coordinate Q l) = τ (D (HC.direction Q l))) ∧
      (∀ z, ν (Polynomial.C z) = μ z) ∧ ν Polynomial.X = τ b ∧
      finiteOver (k := ℂ) (B := Polynomial (RingOf Q)) ν L := by
  let τ := firstMap q p h.symm ℂ
  have ha' : τ a = 0 :=
    first_operator_zero q p h.symm (k := ℂ) a (fun x ↦ ⟨x,ha x⟩)
  let D₀ := τ.toLinearMap.comp D
  have hD : ∀ x y, Commute (D₀ x) (D₀ y) :=
    commuting_residues τ a ha' D (fun x y ↦ ⟨_,hl x y⟩)
  have hk' (c : Q.k) : D₀ ⟨c.val,(Q.mem_k.mp c.prop).1⟩ = 0 :=
    first_operator_zero q p h.symm (k := ℂ) _ (hk c)
  obtain ⟨μ,hμ⟩ := slice_algebra D₀ hD
  obtain ⟨ν,hC,hX⟩ := polynomial_operator μ (τ b)
    (fun z ↦ first_central q p h.symm ℂ b hb (μ z))
  refine ⟨μ,ν,hμ,hC,hX,first_finite q p h.symm ℂ a b D (B := Polynomial (RingOf Q)) ν ?_ ⟨_,hX⟩ ?_⟩
  · exact ⟨0,(map_zero ν).trans ha'.symm⟩
  intro x
  obtain ⟨l,he⟩ := eliminate_compact D₀ hk' x
  exact ⟨Polynomial.C (coordinate Q l),(hC _).trans ((hμ l).trans he.symm)⟩

end BMSZ.AC.Rees
