import CombUnipotent.Homogeneous.ImageCoordinates
import CombUnipotent.Homogeneous.Regular

/-! # Polynomial expressions and the intrinsic algebra of coordinates -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}

variable {X V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Poly.vector {r : X → ι → ℂ} {v : X → V} (h : Poly r v) :
    PolynomialVector (symbols r) v := by
  obtain ⟨F,hF,he⟩ := h
  intro l
  obtain ⟨p,hp⟩ := hF.profile l
  exact symbols_iff.mpr ⟨p,fun x ↦ (hp (r x)).trans (congrArg l (he x))⟩

theorem PolynomialVector.expression [FiniteDimensional ℂ V] {r : X → ι → ℂ} {v : X → V}
    (h : PolynomialVector (symbols r) v) : Poly r v := by
  let e := Module.finBasis ℂ V
  choose p hp using fun j ↦ symbols_iff.mp (h (e.coord j))
  refine ⟨_,Expression.sum Finset.univ (fun j ↦ Expression.pure (p j) (e j)),fun x ↦ ?_⟩
  change (∑ j, MvPolynomial.eval (r x) (p j) • e j) = v x
  simp_rw [hp]
  exact e.sum_repr (v x)

theorem stabilizer_polynomial {i : α} [FiniteDimensional ℂ V] (a : U i →* Module.End ℂ V) :
    Stabilizer.Polynomial U r a ↔ PolynomialAction (symbols (fun u : U i ↦ r u.val)) a :=
  ⟨fun h x ↦ Poly.vector (r := fun u : U i ↦ r u.val) (v := fun u ↦ a u x) (h x),
    fun h x ↦ PolynomialVector.expression (v := fun u : U i ↦ a u x) (h x)⟩

theorem regular_expression {r : X → ι → ℂ} [Algebra.FiniteType ℂ (symbols r)]
    (ha : AllPoints (symbols r)) (f : X → ℂ) :
    (∀ x, RegAt (symbols r) f x) ↔ Poly r f := by
  constructor
  · intro hf
    obtain ⟨p,hp⟩ := symbols_iff.mp (polynomial_of_regular ha hf)
    exact ⟨_,Expression.pure p (1 : ℂ),fun x ↦ by simp [hp]⟩
  · intro hf
    exact RegAt.polynomial (hf.vector (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

end BMSZ.Homogeneous
