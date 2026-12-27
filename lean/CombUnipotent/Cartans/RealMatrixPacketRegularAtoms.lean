import CombUnipotent.Cartans.RealMatrixPacketRegularTypes

/-! # Injectivity of normalized regular characters on the disjoint union of Cartans -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.Atom
open Module Representation
open scoped Classical ComplexConjugate Real

variable {L J : Type} [AddCommGroup L] (H : J → Type) [∀ t, Group (H t)]
  (D : ∀ t, Weights L (H t))

abbrev Tag := Σ t, Parameter (D t)

def tag (p : Tag H D) : Types H := ⟨p.1,p.2.atOrigin⟩

theorem tag_injective : Function.Injective (tag H D) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he := congrArg Sigma.fst h
  change i = j at he
  subst j
  apply congrArg (Sigma.mk i)
  exact Parameter.atOrigin_injective (eq_of_heq (Sigma.mk.inj h).2)

theorem regular_characters {I : Type} [Finite I] (f : I → Tag H D)
    (h : Function.Injective f) :
    LinearIndependent ℂ (fun i ↦ character H (tag H D (f i))) :=
  distinct_characters H (tag H D ∘ f) ((tag_injective H D).comp h)

end BMSZ.Counting.Cartans.OrbitTable.Atom
