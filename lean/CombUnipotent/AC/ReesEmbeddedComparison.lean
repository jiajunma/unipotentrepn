import CombUnipotent.AC.ReesOperatorComparison
import CombUnipotent.AC.ReesPlaneAction
import CombUnipotent.AC.ReesPlaneRational

/-! # The two saturated specializations of an embedded equivariant Rees family
-/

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

universe w

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A M E : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M]
    [Module A M] [AddCommGroup E] [Module ℂ E]
    (τ : Plane →ₐ[ℂ] A) (hc : ∀ r : Plane, ∀ z, Commute (τ r) z)
    (v : G →* Aˣ) (D : Q.g →ₗ[ℂ] A) (ρ : G →* End ℂ E)
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] Plane ⊗[ℂ] E)

/-- The two-parameter family in S3. The coefficient representation may
have infinitely many types. No flatness at the origin is required.
The generating algebra includes the full cover, whereas finiteness
is required over the smaller algebra of parameters and Lie letters. -/
theorem embedded_comparison
    (hK : ClassicalCover s)
    (hj : Function.Injective j)
    (hP : ∀ r : Plane, ∀ x : M, j (τ r • x : M) = r • j x)
    (hjv : ∀ g x, j (operators v (ModuleCat.of A M) g x) = (ρ g).lTensor Plane (j x))
    (hr : Rational s ρ) (ht : FiniteTypes ρ)
    (hl : ∀ x y, D x * D y - D y * D x = (τ (MvPolynomial.X 0)) * D (bracket x y))
    (he : ∀ g (x : Q.g),
      D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * (v g : A) =
        (v g : A) * D x)
    (hk : ∀ c : Q.k, ∃ d : M → M,
      (∀ x, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ • x = (τ (MvPolynomial.X 0)) • d x) ∧
      ∀ x, d ((τ (MvPolynomial.X 1)) • x) = (τ (MvPolynomial.X 1)) • d x)
    (hg : Algebra.adjoin ℂ
      (({(τ (MvPolynomial.X 0)),(τ (MvPolynomial.X 1))} : Set A) ∪
        Set.range D ∪ Set.range fun g : G ↦ (v g : A)) = ⊤)
    [Module.Finite (lieAlgebraPart (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D) M]
    (hd : familyGrading (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D M) :
    let p := planeAction τ hc M 0
    let q := planeAction τ hc M 1
    let h := plane_commute τ hc M 0 1
    let σ := jointMap p q ℂ
    let u := jointUnits v p q
    ∃ ι : Affine.RingOf Q →ₐ[ℂ] jointAlgebra p q,
      (∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l))) ∧
      (∀ g r, ι (Affine.action s g r) =
        (u g : jointAlgebra p q) * ι r * (↑(u g)⁻¹ : jointAlgebra p q)) ∧
      Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : jointAlgebra p q)) = ⊤ ∧
      ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hx
      let Y := atZero σ.toRingHom (joint_onto p q (k := ℂ)) _ hy
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) X ∧
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y ∧
      points ι X = points ι Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))) X Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (points ι X)) X Y ∧
      symbolSupport ι X = symbolSupport ι Y ∧
      ∀ xs : DualPart, symbolSupport ι X ⊆ shapeClosure Q xs →
        ∃ z : KGroup s xs, realizes s ι u xs X z ∧ realizes s ι u xs Y z := by
  exact operator_comparison.{w} s v _ _ (plane_commute τ hc M 0 1)
    (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) (fun _ ↦ rfl) (fun _ ↦ rfl) D hK
    (plane_regular τ j hj hP hc 0) (plane_regular τ j hj hP hc 1)
    (hc _) (hc _) hl he hk hg hd (embedded_rational v ρ j hj hjv hr)
    (embedded_types τ v ρ j hj hP hjv ht)

end BMSZ.AC.Rees
