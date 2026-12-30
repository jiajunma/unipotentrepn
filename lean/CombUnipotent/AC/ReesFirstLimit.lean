import CombUnipotent.AC.ReesFirstSymbols
import CombUnipotent.AC.ReesFirstEvaluation
import CombUnipotent.AC.ReesScalarLocus
import CombUnipotent.AC.ReesPolynomialPoint

/-! # All components of the support from the punctured commutative axis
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
variable {R : Type} [Ring R] [Algebra ℂ R] (σ : A →ₐ[ℂ] R)
    (hs : Function.Surjective σ) (hz : killed σ.toRingHom (finalFibre q p h.symm))
    (ι : RingOf Q →ₐ[ℂ] R)
    (hi : ∀ l, ι (coordinate Q l) = σ (D (HC.direction Q l)))

/-- Equations of the support after removing the scalar zero.
Their zero set is the closure of the punctured support. -/
def puncturedEquations {k B S : Type} [Field k] [CommRing B] [Algebra k B]
    [Ring S] [Algebra k S] (ν : Polynomial B →ₐ[k] S) (L : ModuleCat.{0} S) :
    Ideal (Polynomial B) :=
  Orbit.equations {z ∈ Orbit.points ν L | z Polynomial.X ≠ 0}

include ha hb hi in
theorem first_limit [Module.Finite (lieAlgebraPart a b D) M]
    (hl : ∀ x y, D x * D y - D y * D x = a * D (bracket x y))
    (hk : ∀ c : Q.k, ∀ x : M, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x ∈ p.range) :
    let L := firstSpace q p h.symm ℂ
    let τ := firstMap q p h.symm ℂ
    ∃ (μ : RingOf Q →ₐ[ℂ] firstAlgebra q p h.symm)
      (ν : Polynomial (RingOf Q) →ₐ[ℂ] firstAlgebra q p h.symm),
      (∀ l, μ (coordinate Q l) = τ (D (HC.direction Q l))) ∧
      (∀ z, ν (Polynomial.C z) = μ z) ∧ ν Polynomial.X = τ b ∧
      finiteOver (k := ℂ) (B := Polynomial (RingOf Q)) ν L ∧
      ∀ x : RingOf Q →ₐ[ℂ] ℂ, ∃ y : Polynomial (RingOf Q) →ₐ[ℂ] ℂ,
        (∀ f, y f = x (f.eval 0)) ∧ y Polynomial.X = 0 ∧
        (x ∈ points ι (atZero σ.toRingHom hs (finalFibre q p h.symm) hz) ↔
          puncturedEquations (k := ℂ) (B := RingOf Q) ν L ≤ RingHom.ker y.toRingHom) := by
  let := Affine.finite_type Q
  obtain ⟨μ,ν,hμ,hC,hX,hf⟩ := first_symbols p q h a b ha hb D hl hk
  refine ⟨μ,ν,hμ,hC,hX,hf,fun x ↦ ?_⟩
  obtain ⟨y,hy,h0⟩ := polynomial_point x
  refine ⟨y,hy,h0,?_⟩
  exact scalar_locus ι _ ν _ (firstScalar q p h.symm ℂ)
    (firstSpecial q p h.symm ℂ σ hs hz)
    (first_special_onto q p h.symm ℂ σ hs hz)
    (first_special_zero q p h.symm ℂ σ hs hz)
    (first_evaluation p q h b hb D σ hs hz ι hi μ ν hμ hC hX)
    (fun l ↦ by rw [hX]; exact scalar_smul q p h.symm ℂ b hb l)
    (scalar_regular q p h.symm ℂ) hf x y hy

end BMSZ.AC.Rees
