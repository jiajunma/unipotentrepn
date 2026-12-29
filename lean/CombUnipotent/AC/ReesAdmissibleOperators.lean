import CombUnipotent.AC.ReesAdmissibleFamily

/-! # The acting ring and its representation on the same ambient module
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

include hc in
/-- Present the acting subalgebra as a ring with its faithful inclusion
in the ambient algebra, retaining its action on the given module. -/
theorem admissible_operators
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
    [Module.Finite (lieAlgebraPart (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D) M]
    (hd : familyGrading (τ (MvPolynomial.X 0)) (τ (MvPolynomial.X 1)) D M) :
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
  let S := actionPart τ D v
  refine ⟨S,inferInstance,inferInstance,inferInstance,(fun r : S ↦ r.val),
    ?_,?_,?_,?_⟩
  · exact Subtype.val_injective
  · intro a
    exact ⟨fun ha ↦ ⟨⟨a,ha⟩,rfl⟩,by rintro ⟨r,rfl⟩; exact r.prop⟩
  · exact fun _ _ ↦ rfl
  exact admissible_family s τ hc v D ρ j hK hj hP hjv hr ht hl he hk hd

end BMSZ.AC.Rees
