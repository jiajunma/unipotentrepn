import CombUnipotent.Cartans.DoubleCoset

/-! # Recovering the inducing subgroup and its sign at a base point -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Line

variable {V W : Type} [Group V] [Group W] (L : Line V)

def origin : L.Points := QuotientGroup.mk 1

theorem move_origin (v : V) : L.move v L.origin = QuotientGroup.mk v := by
  change QuotientGroup.mk (v * 1) = _
  rw [mul_one]

theorem fixed_origin (v : V) : L.move v L.origin = L.origin ↔ v ∈ L.incl.range := by
  rw [move_origin,origin,eq_comm,same]
  simp only [one_mul,MonoidHom.mem_range]

theorem origin_weight (a : L.K) : L.weight L.origin (L.incl a) = L.sign a := by
  have h := (L.fixed_origin _).mpr (show L.incl a ∈ L.incl.range from ⟨a,rfl⟩)
  obtain ⟨b,hb⟩ := (L.fixed _ _).mp h
  rw [weight_fixed L hb]
  exact L.sign_independent (Quotient.out_eq L.origin) hb
    ((one_mul (L.incl a)).trans (mul_one _).symm)

variable {M : Line W} (f : V →* W) (p : M.Points)
  (he : ∀ v, L.move v L.origin = L.origin ↔ M.move (f v) p = p)
  (hs : ∀ v, L.weight L.origin v = M.weight p (f v))

include he in
theorem return_at_base (a : L.K) :
    ∃ b, M.Returns p (f (L.incl a)) b :=
  (M.fixed _ _).mp ((he _).mp ((L.fixed_origin _).mpr ⟨a,rfl⟩))

def ofPoint (he : ∀ v, L.move v L.origin = L.origin ↔ M.move (f v) p = p)
    (hs : ∀ v, L.weight L.origin v = M.weight p (f v)) : L.Chart M where
  map := f
  base := p.out
  lift a := Classical.choose (L.return_at_base f p he a)
  square a := Classical.choose_spec (L.return_at_base f p he a)
  full v k h := (L.fixed_origin v).mp ((he v).mpr ((M.fixed _ _).mpr ⟨k,h⟩))
  signs a := by
    rw [← M.weight_fixed (Classical.choose_spec (L.return_at_base f p he a)),
      ← hs,origin_weight]

theorem ofPoint_value (v : V) :
    (L.ofPoint f p he hs).point v = M.move (f v) p :=
  congrArg (M.move (f v)) (Quotient.out_eq p)

end Line

end BMSZ.Counting.Cartans
