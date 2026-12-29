import CombUnipotent.Symmetric.MarkedMonomialModel
import CombUnipotent.Symmetric.MarkedCrossWeight

/-! # The complex Cartan and the map from the real line centralizer -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Frame

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V)
  {G : Type*} [Group G] (ρ : G →* V ≃ₗ[ℂ] V)

def complexFrame : (Fin n → ℂˣ) ≃* (diag B).range :=
  MonoidHom.ofInjective (diag_injective B)

/-- Restriction of the given group map to the two line centralizers. -/
def complexLift : lineGroup B ρ →* (diag B).range where
  toFun g := ⟨ρ g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

def lineValues : lineGroup B ρ →* (Fin n → ℂˣ) :=
  (complexFrame B).symm.toMonoidHom.comp (complexLift B ρ)

theorem diag_lineValues (g : lineGroup B ρ) :
    diag B (lineValues B ρ g) = ρ g.val :=
  congrArg Subtype.val ((complexFrame B).apply_symm_apply (complexLift B ρ g))

/-- An integral weight in flag order gives a character of the complex Cartan. -/
def complexFactor (a : S n) (β : Fin n → ℤ) : (diag B).range →* ℂ :=
  (monomial (arrange a β)).comp (complexFrame B).symm.toMonoidHom

theorem complexFactor_diag (a : S n) (β : Fin n → ℤ) (z : Fin n → ℂˣ) :
    complexFactor B a β (complexFrame B z) = monomial (arrange a β) z :=
  congrArg (monomial (arrange a β)) ((complexFrame B).symm_apply_apply z)

/-- The tensor factor in Definition 4.2, pulled back along the matrix action. -/
def tensorFactor (a : S n) (β : Fin n → ℤ) : lineGroup B ρ →* ℂ :=
  (complexFactor B a β).comp (complexLift B ρ)

theorem tensorFactor_apply (a : S n) (β : Fin n → ℤ) (g : lineGroup B ρ) :
    tensorFactor B ρ a β g = monomial (arrange a β) (lineValues B ρ g) := rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
