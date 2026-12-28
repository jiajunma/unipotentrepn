import CombUnipotent.Theory.GoodIntegralOscillatorPfCoefficient

/-! # Relative invariance after diagonal normalization -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew.Pf
open Equiv Equiv.Perm

variable {ι : Type} [Fintype ι]

theorem field_scale (A : ι → ι → ℂ) (p : Poly ι) (c : ℂ) :
    field A (c • p) = c • field A p := by
  rw [smul_eq_C_mul,field_at_C,C_mul']

theorem preserve {J : ι → Prop} {p : Poly (Slot ι)} (h : Relative J p) (c : ℂ) :
    Relative J (c • p) := by
  constructor
  · intro i j
    rw [scalar,scalar,← smul_add,h.skew,smul_zero]
  · intro t ht u
    obtain ⟨h₁,h₂⟩ := h.support t ht u
    rw [scalar,scalar,h₁,h₂,smul_zero]
    exact ⟨rfl,rfl⟩
  · intro r t hr ht he
    rw [field_scale,h.fixed r t hr ht he,smul_zero]
  intro r hr
  rw [field_scale,h.determinant _ hr]

variable {n j : ℕ}

theorem normalized (h : j ≤ n) : Relative (head j) (principalPfaffian n j) :=
  preserve (laws h) _

theorem minors (n : ℕ) : Minors (principalPfaffian n) :=
  ⟨fun _ h ↦ present h,fun _ _ h ↦ normalized h⟩

theorem unit (n : ℕ) : principalPfaffian n 0 = 1 := by
  have hm : minor n 0 = 1 := by
    rw [formula (Nat.zero_le n),raw]
    simp [term,eps]
  have he : exponent n 0 = 0 := by
    ext x
    simp [exponent_apply,head]
  simp [principalPfaffian,hm,he]

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
