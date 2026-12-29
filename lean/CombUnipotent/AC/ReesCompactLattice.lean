import CombUnipotent.AC.ReesLatticeDegree
import CombUnipotent.AC.ReesLatticeFinite
import CombUnipotent.AC.ReesLatticePlane
import CombUnipotent.AC.ReesLatticeLowering
import CombUnipotent.AC.ReesAdmissibleOperators

/-! # Iterated specialization on a graded stable compact lattice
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
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift

universe w

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    {Y E : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup E] [Module ℂ E]
    (D₀ : Q.g →ₗ[ℂ] End Plane Y) (ρ₀ : G →* End Plane Y)
    {P : Submodule Plane Y} (hD : Preserves D₀ P) (hρ : Stable ρ₀ P)

set_option maxHeartbeats 2400000 in
/-- Apply S3 directly to a coefficient lattice, using the hypotheses
on the enlarged compact family and the actions on the ambient space. -/
theorem compact_lattice (hK : ClassicalCover s)
    (hf : Module.Finite (part D₀) (overPart D₀ hD))
    (F₀ : ℕ → End ℂ Y) (hsum : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F₀ i y = y)
    (hg : CompactLift.Graded F₀ P)
    (hp : ∀ i : Fin 2, Raises F₀ (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ x, Raises F₀ (D₀ x))
    (ρ : G →* End ℂ E) (j : Y →ₗ[Plane] Plane ⊗[ℂ] E)
    (hj : Set.InjOn j P)
    (hjv : ∀ g y, j (ρ₀ g y) = (ρ g).lTensor Plane (j y))
    (hr : Rational s ρ) (ht : FiniteTypes ρ)
    (hl : ∀ x y, D₀ x * D₀ y - D₀ y * D₀ x = scalar Y Columns.t * D₀ (bracket x y))
    (he : ∀ g (x : Q.g),
      D₀ ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * ρ₀ g =
        ρ₀ g * D₀ x)
    (hk : ∀ c : Q.k, ∃ d : End Plane Y, (∀ y, d y ∈ translates ρ₀ y) ∧
      ∀ y, D₀ ⟨c.val,(Q.mem_k.mp c.prop).1⟩ y = Columns.t • d y) :
    let τ := latticePlane P
    let D := latticeLie D₀ hD
    let v := latticeUnit ρ₀ hρ
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℂ S) (_ : Module S P)
      (i : S → End Plane P), Function.Injective i ∧
      (∀ a, a ∈ actionPart (A := End Plane P) τ D v ↔ ∃ r, i r = a) ∧
      (∀ (a : S) (x : P), a • x = i a x) ∧
    ∃ (π : Plane →ₐ[ℂ] S) (F : Q.g →ₗ[ℂ] S) (r : G →* Sˣ)
      (hπ : ∀ z : Plane, ∀ x, Commute (π z) x),
      (∀ z, i (π z) = τ z) ∧ (∀ x, i (F x) = D x) ∧
      (∀ g, i (r g : S) = (v g : End Plane P)) ∧
      let p := planeAction π hπ P 0
      let q := planeAction π hπ P 1
      let h := plane_commute π hπ P 0 1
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
  have : Module.Finite (lieAlgebraPart (latticePlane P (MvPolynomial.X 0))
      (latticePlane P (MvPolynomial.X 1)) (latticeLie D₀ hD)) P :=
    lattice_finite D₀ hD hf
  let i : underlying (algebraMap ℂ (End Plane P)) (ModuleCat.of (End Plane P) P)
      →ₗ[ℂ] Plane ⊗[ℂ] E :=
    { toFun := fun x ↦ j (x : P).val
      map_add' := fun x y ↦ map_add j (x : P).val (y : P).val
      map_smul' := fun c x ↦ map_smul (j.restrictScalars ℂ) c (x : P).val }
  have hi : Function.Injective i :=
    fun x y e ↦ Subtype.ext (hj (x : P).prop (y : P).prop e)
  have hiP : ∀ r : Plane, ∀ x : P, i (latticePlane P r • x : P) = r • i x :=
    fun r x ↦ map_smul j r x.val
  have hiG : ∀ g x,
      i (operators (latticeUnit ρ₀ hρ) (ModuleCat.of (End Plane P) P) g x) =
        (ρ g).lTensor Plane (i x) := fun g x ↦ hjv g (x : P).val
  have hL := lattice_bracket D₀ hD bracket hl
  have hE := lattice_covariance D₀ hD ρ₀ hρ
    (fun g x ↦ ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩) he
  have hC : ∀ c : Q.k, ∃ d : P → P,
      (∀ x, latticeLie D₀ hD ⟨c.val,(Q.mem_k.mp c.prop).1⟩ x = Columns.t • d x) ∧
      ∀ x, d (Columns.s • x) = Columns.s • d x := by
    intro c
    obtain ⟨d,ht',he'⟩ := hk c
    exact lattice_lower D₀ hD ρ₀ hρ _ d ht' he'
  have hdeg := lattice_degree D₀ hD F₀ hsum hg hp hd
  have answer := admissible_operators.{w} (M := P) (A := End Plane P) (E := E)
    s (latticePlane P) (latticePlane_commute P) (latticeUnit ρ₀ hρ)
    (latticeLie D₀ hD) ρ i hK hi hiP hiG hr ht hL hE hC hdeg
  exact answer

end BMSZ.AC.Rees
