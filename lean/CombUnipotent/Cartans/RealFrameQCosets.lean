import CombUnipotent.Cartans.RealFrameQArrows

/-! # A coset test for two marked families on a common source -/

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

abbrev Entry.line := onSubgroup A.stab A.sign

abbrev Entry.coset (w : W) : A.line.Points := QuotientGroup.mk w

theorem Entry.move (a b w : W) :
    A.line.move w (A.coset a) = A.coset b ↔ b⁻¹*w*a ∈ A.stab := by
  change (QuotientGroup.mk (w*a) : A.line.Points) = QuotientGroup.mk b ↔ _
  rw [eq_comm,QuotientGroup.eq,← mul_assoc]
  change b⁻¹*w*a ∈ A.stab.subtype.range ↔ _
  rw [Subgroup.range_subtype]

variable (ρ : W →* CartanSp.Cross B G) (x : Marked C M e o)
  (hs : ∀ w, w ∈ A.stab ↔ x.Related x (ρ w))

namespace Marked

include hs in
theorem move_iff {y z : Marked C M e o} {a b : W}
    (h : x.Related y (ρ a)) (k : x.Related z (ρ b)) (w : W) :
    A.line.move w (A.coset a) = A.coset b ↔ y.Related z (ρ w) := by
  rw [Entry.move,hs,map_mul,map_mul,map_inv]
  exact (h.replace _ k).symm

def representative (p : A.line.Points) := x.translated (ρ p.out)

include hs in
theorem moved (p q : A.line.Points) (w : W) :
    (representative A ρ x p).Related (representative A ρ x q) (ρ w) ↔ A.line.move w p = q := by
  rw [representative,representative,translated_related,← map_inv,← map_mul,← map_mul,← hs,
    ← Entry.move]
  rw [show A.coset p.out = p from Quotient.out_eq p,
    show A.coset q.out = q from Quotient.out_eq q]

end Marked

end BMSZ.Counting.CartanQ.Langlands
