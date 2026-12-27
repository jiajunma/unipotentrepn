import CombUnipotent.Cartans.RealFrameQConjugate

/-! # Composition and inversion of real cross-action transporters -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model T K L t s r} {e : B ⊕ G ≃ Axis T K} {o : I t s r ≃ Fin n}

namespace Marked
variable (x y : Marked C M e o) (a b w : CartanSp.Cross B G)

theorem refl : x.Related x 1 := by
  rw [related_iff]
  exact ⟨1,by simp⟩

variable {x y a b} {z : Marked C M e o}

theorem Related.trans (h : x.Related y a) (k : y.Related z b) : x.Related z (b*a) := by
  obtain ⟨g,hg⟩ := (x.related_iff y a).mp h
  obtain ⟨i,hi⟩ := (y.related_iff z b).mp k
  rw [related_iff]
  exact ⟨i*g,by rw [map_mul,← mul_assoc,hi,mul_assoc,hg,map_mul,mul_assoc]⟩

theorem Related.symm (h : x.Related y a) : y.Related x a⁻¹ := by
  obtain ⟨g,hg⟩ := (x.related_iff y a).mp h
  rw [related_iff]
  exact ⟨g⁻¹,by rw [map_inv,map_inv,eq_inv_mul_iff_mul_eq,← mul_assoc,← hg,
    mul_inv_cancel_right]⟩

theorem Related.replace (h : x.Related y a) (k : x.Related z b) :
    y.Related z w ↔ x.Related x (b⁻¹*w*a) := by
  constructor
  · intro hw
    rw [mul_assoc]
    exact (h.trans hw).trans k.symm
  · intro hw
    simpa using ((h.symm.trans hw).trans k)

end Marked

end BMSZ.Counting.CartanQ.Langlands
