import CombUnipotent.AC.ReesWeakAxes

/-! # Keeping the weak readings on the same lattice and the same coordinate algebra -/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra
open OrbitFibre
open scoped TensorProduct

open Homogeneous hiding Poly

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A M E : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M]
    [Module A M] [AddCommGroup E] [Module ℂ E]
    (τ : Plane →ₐ[ℂ] A) (hc : ∀ r : Plane, ∀ z, Commute (τ r) z)
    (v : G →* Aˣ) (D : Q.g →ₗ[ℂ] A) (ρ : G →* End ℂ E)
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] Plane ⊗[ℂ] E)

/-- The two-axis comparison together with the common weak reading on each
containing shape. All assertions use one choice of operators and fibres. -/
def weakComparison (hK : ClassicalCover s)
    {X : Type} [AddCommGroup X] [Module ℂ X] (N : HC s X) : Prop :=
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℂ S) (_ : Module S M)
      (i : S → A), Function.Injective i ∧
      (∀ a, a ∈ actionPart (A := A) τ D v ↔ ∃ r, i r = a) ∧
      (∀ (a : S) (x : M), a • x = i a • x) ∧
    ∃ (π : Plane →ₐ[ℂ] S) (F : Q.g →ₗ[ℂ] S) (r : G →* Sˣ)
      (hπ : ∀ z : Plane, ∀ x, Commute (π z) x),
      (∀ z, i (π z) = τ z) ∧ (∀ x, i (F x) = D x) ∧
      (∀ g, i (r g : S) = (v g : A)) ∧
      let p := planeAction π hπ M 0
      let q := planeAction π hπ M 1
      let h := plane_commute π hπ M 0 1
      let σ := jointMap p q ℂ
      let u := jointUnits r p q
      ∃ ι : Affine.RingOf Q →ₐ[ℂ] jointAlgebra p q,
        (∀ l, ι (Affine.coordinate Q l) = σ (F (HC.direction Q l))) ∧
        (∀ g r, ι (Affine.action s g r) =
          (u g : jointAlgebra p q) * ι r * (↑(u g)⁻¹ : jointAlgebra p q)) ∧
        Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : jointAlgebra p q)) = ⊤ ∧
        ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
        let W := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hx
        let Y := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hy
        withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) W ∧
        withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y ∧
        points ι W = points ι Y ∧
        sameClass.{0} (withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))) W Y ∧
        sameClass.{0} (withinSet ι (rationalDomain s u) (points ι W)) W Y ∧
        symbolSupport ι W = symbolSupport ι Y ∧
        (∀ T : HC.Filtration N, Symbols.support Q T.levels.Gr = symbolSupport ι W) ∧
        (let L := firstSpace q p h.symm ℂ
         let f := firstMap q p h.symm ℂ
         ∃ (μ : Affine.RingOf Q →ₐ[ℂ] firstAlgebra q p h.symm)
           (ν : Polynomial (Affine.RingOf Q) →ₐ[ℂ] firstAlgebra q p h.symm),
           (∀ l, μ (Affine.coordinate Q l) = f (F (HC.direction Q l))) ∧
           (∀ z, ν (Polynomial.C z) = μ z) ∧ ν Polynomial.X = f (π (MvPolynomial.X 1)) ∧
           finiteOver (k := ℂ) (B := Polynomial (Affine.RingOf Q)) ν L ∧
           ∀ x : Q.p, ∃ y : Polynomial (Affine.RingOf Q) →ₐ[ℂ] ℂ,
             (∀ g, y g = Affine.evaluate x (g.eval 0)) ∧ y Polynomial.X = 0 ∧
             ∀ T : HC.Filtration N, x.val ∈ Symbols.support Q T.levels.Gr ↔
               puncturedEquations (k := ℂ) (B := Affine.RingOf Q) ν L ≤ RingHom.ker y.toRingHom) ∧
        Nonempty (HC.Filtration N) ∧
          ∀ xs : DualPart, symbolSupport ι W ⊆ shapeClosure Q xs →
            ∃ (z : KGroup s xs) (z' : KGroup (dualCover s) xs),
              realizes s ι u xs W z ∧ realizes s ι u xs Y z ∧
              realizes (dualCover s) ι u xs W z' ∧ realizes (dualCover s) ι u xs Y z' ∧
              weakAgreement ι xs N W Y z z' ∧
              (∀ T : HC.Filtration N, (∃ m, power T.levels.Gr (output Q xs) m = ⊥) ∧
                (Mixed.classes s xs).valid T.good.graded ∧
                (Mixed.classes (dualCover s) xs).valid T.good.graded ∧
                (Mixed.classes s xs).value T.good.graded = z ∧
                (Mixed.classes (dualCover s) xs).value T.good.graded = z' ∧
                Bundles.cycle hK xs T.good.graded = Bundles.extend hK xs z ∧
                T.targetCycle hK xs = Bundles.extend (dual_classical hK) xs z')

end BMSZ.AC.Rees
