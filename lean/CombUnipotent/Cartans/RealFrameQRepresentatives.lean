import CombUnipotent.Cartans.RealFrameQCosets

/-! # Exactly one coset for each real class and a return test at every point -/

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
variable [Finite W] (A : Entry W)

variable (ρ : W →* CartanSp.Cross B G) (x : Marked C M e o)
  (hs : ∀ w, w ∈ A.stab ↔ x.Related x (ρ w))

namespace Marked

include hs in
theorem coset_class {y : Marked C M e o} {a : W} (h : x.Related y (ρ a)) (p : A.line.Points) :
    (representative A ρ x p).Related y 1 ↔ p = A.coset a := by
  have he : x.Related x (ρ 1) := by rw [map_one]; exact x.refl
  have hc := x.move_iff A ρ hs he h p.out
  have hh : A.line.move p.out (A.coset 1) = p := by
    change (QuotientGroup.mk (p.out * 1) : A.line.Points) = p
    rw [mul_one]
    exact Quotient.out_eq p
  rw [hh] at hc
  have hp := x.translated_related y (ρ p.out) 1 1
  rw [identity,inv_one,one_mul,one_mul] at hp
  exact hp.trans hc.symm

include hs in
theorem classify {y : Marked C M e o} (h : ∃ a, x.Related y (ρ a)) :
    ∃! p : A.line.Points, (representative A ρ x p).Related y 1 := by
  obtain ⟨a,ha⟩ := h
  exact ⟨A.coset a,(x.coset_class A ρ hs ha _).mpr rfl,
    fun p hp ↦ (x.coset_class A ρ hs ha p).mp hp⟩

theorem fixed_via {p : A.line.Points} {w : W} {k : A.stab} (h : A.line.Returns p w k)
    (f : V ≃ₗ[ℂ] V) :
    (representative A ρ x p).Via (representative A ρ x p) (ρ w) f ↔ x.Via x (ρ k.val) f := by
  change p.out * k.val = w * p.out at h
  rw [representative,translated_via,← map_inv,← map_mul,← map_mul,
    mul_assoc,← h,inv_mul_cancel_left]

end Marked

end BMSZ.Counting.CartanQ.Langlands
