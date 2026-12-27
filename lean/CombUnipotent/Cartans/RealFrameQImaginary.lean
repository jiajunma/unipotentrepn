import CombUnipotent.Cartans.RealFrameQEntry

/-! # Equation (4.6) on the real returning normalizer -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

variable {W : Type} [Group W]

open Cartans
local instance : DecidableEq (Fin 0) := fun _ _ ↦ Classical.propDecidable _

namespace Marked
variable (x : Marked C M e o) (h : x.read = 1) (ρ : W →* CartanSp.Cross B G)
  [Fintype T] (χ : L →* ℂ) (hc : ∀ z, χ z * χ z = 1)

def entry (h : x.read = 1) (ρ : W →* CartanSp.Cross B G) (χ : L →* ℂ)
    (hc : ∀ z, χ z * χ z = 1) : Entry W where
  stab := x.stab ρ h
  sign := (imaginary _ χ).comp (x.returning h ρ)
  quadratic z := by
    let w := x.returning h ρ z
    change eta w.1 * χ w.2 * (eta w.1 * χ w.2) = _
    rw [mul_mul_mul_comm,eta_sq,hc,one_mul]

theorem member (w : W) :
    w ∈ (x.entry h ρ χ hc).stab ↔ ∃ f, x.Via x (ρ w) f := Iff.rfl

variable (w : (x.entry h ρ χ hc).stab)

theorem matrix :
    ∃ f, x.Via x (ρ w.val) f ∧ f ∈ C.compactGroup :=
  (x.returned _ h (x.returning_eq h ρ w)).1

theorem value {f : V ≃ₗ[ℂ] V} (hf : x.Via x (ρ w.val) f)
    {g : H (Fin t) × L} (hg : Carries (x.place.through x.place f) (M.W.lines g)) :
    (x.entry h ρ χ hc).sign w = imaginary _ χ g := by
  have hk := (x.returned _ h (x.returning_eq h ρ w)).2 f hf
  rw [M.W.faithful (hg.unique hk),move_sign]
  rfl

end Marked

end BMSZ.Counting.CartanQ.Langlands
