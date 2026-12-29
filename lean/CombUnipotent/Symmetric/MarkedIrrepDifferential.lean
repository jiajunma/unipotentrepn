import CombUnipotent.Symmetric.MarkedTorusDifferential
import CombUnipotent.Symmetric.MarkedIrrepTwist

/-! # Testing the differential on every vector of a Cartan representation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Det

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {u : Bool} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) {G : Type} [Group G] [IsMulCommutative G] (e : x.motions u → G)

def CoefficientDifferential (P : FiniteIrrep G) (d : Dual ℂ (diagonalLie B)) : Prop :=
  ∀ (v : x.motions u) (y : P.V) (ℓ : Dual ℂ P.V),
    HasDerivAt (fun t : ℝ ↦ ℓ (P.act (e (t • v)) y))
      (ℓ (d ((diagonalEquiv B).symm v.val) • y)) 0

theorem coefficient_differential_iff (P : FiniteIrrep G) (d : Dual ℂ (diagonalLie B)) :
    CoefficientDifferential B e P d ↔ HasCartanDifferential B e P.character d :=
  ⟨fun h v ↦ character_hasDerivAt P (fun t ↦ e (t • v)) _ (h v),
    fun h v ↦ coefficient_hasDerivAt P (fun t ↦ e (t • v)) _ (h v)⟩

theorem tensor_differential (h₀ : e 0 = 1) (P Q : FiniteIrrep G) (χ : G →* ℂ)
    (he : Nonempty ((P.act.tprod (characterLine χ)).Equiv Q.act))
    {d d' : Dual ℂ (diagonalLie B)} (hp : CoefficientDifferential B e P d)
    (hχ : HasCartanDifferential B e χ d') : CoefficientDifferential B e Q (d + d') := by
  rw [coefficient_differential_iff, (P.class_twist χ Q).mp he]
  exact ((coefficient_differential_iff B e P d).mp hp).mul hχ h₀

theorem irrep_differential (P : FiniteIrrep (x.torus u)) (h : Continuous P.character) :
    ∃! d : Dual ℂ (diagonalLie B), CoefficientDifferential B ray P d := by
  simp only [coefficient_differential_iff]
  exact exists_differential B P.character h

theorem irrep_lift_differential (P : FiniteIrrep x.detCover) (h : Continuous P.character) :
    ∃! d : Dual ℂ (diagonalLie B), CoefficientDifferential B up P d := by
  simp only [coefficient_differential_iff]
  exact exists_lift_differential B P.character h

end BMSZ.Counting.Symmetric.Marked.Cartan
