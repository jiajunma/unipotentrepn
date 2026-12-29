import CombUnipotent.Symmetric.MarkedScalarIrrep

/-! # Pullback and the actual tensor product with a line character -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module

variable {G H : Type} [Group G] [Group H] [IsMulCommutative G] (P : FiniteIrrep G)

def pull (e : H ≃* G) : FiniteIrrep H where
  V := P.V
  act := P.act.comp e.toMonoidHom
  simple := irreducible_of_dimension_one _ P.dimension

theorem character_pull [IsMulCommutative H] (e : H ≃* G) :
    (P.pull e).character = P.character.comp e.toMonoidHom :=
  (P.pull e).character_unique _ (fun g ↦ P.character_apply (e g))

def twistAction (χ : G →* ℂ) : Representation ℂ G P.V where
  toFun g := χ g • P.act g
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' g h := by
    ext v
    simp only [map_mul, LinearMap.smul_apply, mul_apply_eq_comp, map_smul, mul_smul]
    exact smul_comm _ _ _

omit [IsMulCommutative G] in
theorem twistAction_apply (χ : G →* ℂ) (g : G) (v : P.V) :
    P.twistAction χ g v = χ g • P.act g v := rfl

def twist (χ : G →* ℂ) : FiniteIrrep G where
  V := P.V
  act := P.twistAction χ
  simple := irreducible_of_dimension_one _ P.dimension

theorem character_twist (χ : G →* ℂ) :
    (P.twist χ).character = P.character * χ := by
  apply character_unique
  intro g
  change ∀ v : P.V, χ g • P.act g v = (P.character g * χ g) • v
  intro v
  rw [P.character_apply, mul_comm, mul_smul]

def twistEquiv (χ : G →* ℂ) :
    (P.act.tprod (characterLine χ)).Equiv (P.twist χ).act :=
  Representation.Equiv.mk (TensorProduct.rid ℂ P.V) fun g ↦ by
    apply TensorProduct.ext'
    intro v z
    change (characterLine χ g z) • P.act g v = χ g • P.act g (z • v)
    change (χ g * z) • P.act g v = χ g • P.act g (z • v)
    rw [map_smul, mul_smul]

theorem class_twist (χ : G →* ℂ) (Q : FiniteIrrep G) :
    Nonempty ((P.act.tprod (characterLine χ)).Equiv Q.act) ↔ Q.character = P.character * χ := by
  rw [← P.character_twist, ← class_iff, class_eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm.trans (P.twistEquiv χ)⟩,
    fun ⟨e⟩ ↦ ⟨(P.twistEquiv χ).trans e.symm⟩⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
