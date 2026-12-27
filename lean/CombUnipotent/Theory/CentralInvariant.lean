import CombUnipotent.Theory.CentralStable

/-! # The intrinsic maximal stable ideal in JAMS Section 2.1 -/

noncomputable section
namespace BMSZ.Theory.Central
open scoped Classical

open BMSZ.Theory.TypeAPacket

variable {R : Type} [Ring R] [Algebra ℂ R]
    {I M : TwoSidedIdeal R} {χ ψ : Character R}
variable {Z : Type}

namespace Extension
variable (F : Extension R Z)

/-- The complex adjoint action, with a representative of the outer
component. For a connected group the representative may be the identity. -/
structure Action (F : Extension R Z) (H : Type) [Group H] where
  act : H →* (R ≃ₐ[ℂ] R)
  allowed : ∀ g, F.Allowed (act g)
  exchange : ∃ g, act g = F.swap

namespace Action
variable {F} {H : Type} [Group H] (A : Action F H)

/-- Vanishing on the kernel of the character on the invariant center. -/
def OverFixed (χ : Character R) (I : TwoSidedIdeal R) :=
  ∀ z : Subalgebra.center ℂ R, (∀ g, A.act g z.val = z.val) → χ z = 0 → z.val ∈ I

def Admissible (χ : Character R) (I : TwoSidedIdeal R) :=
  I ≠ ⊤ ∧ A.OverFixed χ I ∧ ∀ g, ∀ x ∈ I, A.act g x ∈ I

theorem equations (h : A.OverFixed χ I) : F.Equations χ I := by
  intro z
  have he : χ (F.inv z - algebraMap ℂ _ (χ (F.inv z))) = 0 := by
    rw [map_sub,AlgHom.commutes]; exact sub_self _
  apply h _ _ he
  intro g
  simp only [Subalgebra.coe_sub,Subalgebra.coe_algebraMap,map_sub,AlgEquiv.commutes,
    (A.allowed g).1 z]

theorem core_over (u : Duflo R) (χ : Character R) : A.OverFixed χ (F.core u χ) := by
  intro z hz he
  obtain ⟨g,hg⟩ := A.exchange
  have hw : onCenter F.swap z = z := Subtype.ext (hg ▸ hz g)
  refine ⟨(maximal_spec u χ).2 z he,(maximal_spec u _).2 z ?_⟩
  change χ (onCenter F.swap z) = 0
  rwa [hw]

theorem core_greatest (u : Duflo R) (χ : Character R) :
    IsGreatest {I | A.Admissible χ I} (F.core u χ) := by
  refine ⟨⟨F.proper u χ,A.core_over u χ,fun g x hx ↦
    (F.stable u χ (A.allowed g) x).mpr hx⟩,?_⟩
  intro I h
  obtain ⟨g,hg⟩ := A.exchange
  exact F.greatest u h.1 (A.equations h.2.1) fun x hx ↦ hg ▸ h.2.2 g x hx

theorem maximal_iff (u : Duflo R) (χ : Character R) (I : TwoSidedIdeal R) :
    Maximal (A.Admissible χ) I ↔ I = F.core u χ := by
  have h := A.core_greatest u χ
  refine ⟨fun hi ↦ le_antisymm (h.2 hi.1) (hi.2 h.1 (h.2 hi.1)),?_⟩
  rintro rfl
  exact ⟨h.1,fun _ hi _ ↦ h.2 hi⟩

end Action
end Extension

end BMSZ.Theory.Central
