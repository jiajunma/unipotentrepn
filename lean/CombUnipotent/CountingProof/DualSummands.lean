import CombUnipotent.CountingProof.NeutralParity
import CombUnipotent.CountingProof.CartanOpposite

/-! # The original parity summands in the complex dual space

The two subspaces come from irreducible submodules of the
specified triple. A skew neutral operator pairs only opposite
weights. Opposite integers have the same parity.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V}

open Neutral
variable (A : Triple D)

theorem parity_orthogonal {p q : ℕ} (hp : p < 2) (hq : q < 2) (hne : p ≠ q)
    {x y : V} (hx : x ∈ paritySum (operators A) p)
    (hy : y ∈ paritySum (operators A) q) : D.B x y = 0 := by
  have hxle : paritySum (operators A) p ≤ LinearMap.ker (D.B.flip y) := by
    rw [paritySum_eq _ _ hp]
    apply Submodule.span_le.mpr
    rintro u ⟨a, ha, hu⟩
    have hyle : paritySum (operators A) q ≤ LinearMap.ker (D.B u) := by
      rw [paritySum_eq _ _ hq]
      apply Submodule.span_le.mpr
      rintro v ⟨b, hb, hv⟩
      apply LinearMap.mem_ker.mpr
      apply skew_pairing D.B A.H.val ((mem_lie D _).mp A.H.prop) hu hv
      intro h
      have h' : b = -a := by exact_mod_cast h
      omega
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hyle hy))
  exact LinearMap.mem_ker.mp (hxle hx)

theorem parity_nondegenerate (h : formKind f ≠ .linear) {p : ℕ} (hp : p < 2) :
    (D.B.restrict (paritySum (operators A) p)).Nondegenerate := by
  have hb : D.B.Nondegenerate := by
    cases hk : formKind f with
    | linear => exact (h hk).elim
    | alternating => exact (D.alternating hk).1
    | orthogonal => exact (D.orthogonal hk).1
  have split (x : V) : x ∈ paritySum (operators A) p ⊔ paritySum (operators A) (1-p) := by
    rw [(parity_complement (operators A) p hp).sup_eq_top]
    trivial
  constructor
  · intro x hx
    apply Subtype.ext
    apply hb.1
    intro y
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (split y)
    have hxu : D.B x.val u = 0 := hx ⟨u, hu⟩
    rw [map_add, hxu, parity_orthogonal A hp (by omega) (by omega) x.prop hv, zero_add]
  · intro y hy
    apply Subtype.ext
    apply hb.2
    intro x
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (split x)
    have huy : D.B u y.val = 0 := hy ⟨u, hu⟩
    rw [map_add, LinearMap.add_apply, huy,
      parity_orthogonal A (by omega) hp (by omega) hv y.prop, zero_add]

def badBlock : Submodule ℂ V := paritySum (operators A) (1-goodBit n f)
def goodBlock : Submodule ℂ V := paritySum (operators A) (goodBit n f)

theorem block_complement : IsCompl (badBlock A) (goodBlock A) :=
  (parity_complement (operators A) _ (bit_lt n f)).symm

theorem block_orthogonal {x y : V} (hx : x ∈ badBlock A) (hy : y ∈ goodBlock A) :
    D.B x y = 0 :=
  parity_orthogonal A (p := 1-goodBit n f) (by omega) (bit_lt n f)
    (by have := bit_lt n f; omega) hx hy

end BMSZ.Counting.DualGroup
