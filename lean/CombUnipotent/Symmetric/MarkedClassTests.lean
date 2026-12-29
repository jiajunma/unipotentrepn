import CombUnipotent.Symmetric.MarkedClassRepresentatives

/-! # The three tests on action classes in Counting Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {n : ℕ} {x : Marked n} {u : Bool} (B : Basis (Fin n) ℂ V)
  (e : x.motions u → G)

/-- The tensor factor acts on an actual complex line. The condition
refers to isomorphism of representations before taking classes. -/
def classTensor (p q : IrrepClasses G) (χ : G →* ℂ) : Prop :=
  ∀ P Q : FiniteIrrep G, P.classOf = p → Q.classOf = q →
    Nonempty ((P.act.tprod (characterLine χ)).Equiv Q.act)

def classDerivative (p : IrrepClasses G) (d : Dual ℂ (diagonalLie B)) : Prop :=
  ∀ P : FiniteIrrep G, P.classOf = p → CoefficientDifferential B e P d

/-- Specialize to the identity and one on an ordinary group, or to
the central flip and minus one on a genuine sheet. -/
def classValue (p : IrrepClasses G) (z : G) (c : ℂ) : Prop :=
  ∀ P : FiniteIrrep G, P.classOf = p → ∀ v, P.act z v = c • v

variable [IsMulCommutative G] {p q : IrrepClasses G}

theorem classTensor_iff (P Q : FiniteIrrep G) (hp : P.classOf = p) (hq : Q.classOf = q)
    (χ : G →* ℂ) :
    classTensor p q χ ↔ Nonempty ((P.act.tprod (characterLine χ)).Equiv Q.act) := by
  rw [classTensor, all_tensor_iff, P.class_twist, representative_character p P hp,
    representative_character q Q hq]

theorem classDerivative_iff (P : FiniteIrrep G) (hp : P.classOf = p)
    (d : Dual ℂ (diagonalLie B)) :
    classDerivative B e p d ↔ CoefficientDifferential B e P d := by
  rw [classDerivative, all_coefficients_iff, coefficient_differential_iff,
    representative_character p P hp]

theorem classValue_iff (P : FiniteIrrep G) (hp : P.classOf = p) (z : G) (c : ℂ) :
    classValue p z c ↔ ∀ v, P.act z v = c • v := by
  rw [classValue, all_values_iff, ← P.character_at, representative_character p P hp]

theorem classValue_one (p : IrrepClasses G) : classValue p 1 1 :=
  (all_values_iff p 1 1).mpr (ordinary_class_value p)

end BMSZ.Counting.Symmetric.Marked.Cartan
