import CombUnipotent.CountingProof.DualSummands
import CombUnipotent.CountingProof.ParityRestriction

/-! # The restricted dual model and triple on a parity summand
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r m n : ℕ} {f g : Family} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : Model r f V}

variable (A : Triple D) (p : ℕ)

/-- The form is the restriction of the original one. The target family
specifies the rank convention and the appropriate isometry group. -/
def parityModel (hk : formKind g = formKind f)
    (hs : finrank ℂ (Neutral.paritySum (operators A) p) = dimension m g)
    (hq : g = .AH → m % 2 = 0) (hp : p < 2) :
    Model m g (Neutral.paritySum (operators A) p) where
  size := hs
  quaternionic := hq
  B := D.B.restrict _
  linear h := by
    rw [D.linear (hk.symm.trans h)]
    rfl
  alternating h := by
    have ht := hk.symm.trans h
    exact ⟨parity_nondegenerate A (by rw [ht]; decide) hp,
      fun x ↦ (D.alternating ht).2 x.val⟩
  orthogonal h := by
    have ht := hk.symm.trans h
    exact ⟨parity_nondegenerate A (by rw [ht]; decide) hp,
      (D.orthogonal ht).2.restrict _⟩

variable {U : Submodule ℂ V} (C : Model m g U)

/-- Restrict a skew operator without changing the underlying subspace. -/
def onBlock (X : lie D) (h : ∀ x ∈ U, X.val x ∈ U) (hc : C.B = D.B.restrict U) :
    lie C :=
  ⟨X.val.restrict h, (mem_lie C _).mpr (by
    rw [hc]
    exact skew_restrict D.B U X.val ((mem_lie D _).mp X.prop) h)⟩

/-- The three restrictions satisfy the triple equations in the smaller Lie algebra. -/
def blockTriple (hs : Neutral.Stable (operators A) U) (hc : C.B = D.B.restrict U) :
    Triple C where
  H := onBlock C A.H hs.neutral hc
  E := onBlock C A.E hs.raise hc
  F := onBlock C A.F hs.lower hc
  ef := Subtype.ext
    (restricted_bracket U A.H.val A.E.val A.F.val hs.neutral hs.raise hs.lower (operators A).ef)
  he := Subtype.ext
    (restricted_weight U A.H.val A.E.val hs.neutral hs.raise 2 (operators A).he)
  hf := Subtype.ext
    (restricted_weight U A.H.val A.F.val hs.neutral hs.lower (-2) (operators A).hf)

theorem blockTriple_H (hs : Neutral.Stable (operators A) U) (x : U)
    (hc : C.B = D.B.restrict U) :
    ((blockTriple A C hs hc).H.val x).val = A.H.val x.val := rfl

end BMSZ.Counting.DualGroup
