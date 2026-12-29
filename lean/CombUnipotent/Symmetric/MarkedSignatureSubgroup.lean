import CombUnipotent.Symmetric.MarkedUnitaryFrame
import CombUnipotent.CountingProof.UnitaryAction

/-! # The full line subgroup in signature coordinates, with either cover label -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Frame Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature
open scoped Matrix

namespace Sheet

variable {n : ℕ} {g : GroupLabel}

def linear (g : GroupLabel) : group g →* V g ≃ₗ[ℂ] V g :=
  (signatureSpace g).group.subtype.comp (UnitaryBlocks.action g)

theorem linear_apply (k : group g) (v : V g) :
    linear g k v = projection g k *ᵥ v := rfl

theorem ext {k l : group g} (he : linear g k = linear g l) (hs : scalar g k = scalar g l) :
    k = l :=
  Subtype.ext (Prod.ext ((automorphism g).injective he) (Units.ext hs))

variable (B : Basis (Fin n) ℂ (V g))

abbrev Lines := lineGroup B (linear g)

def forget : Lines B →* lineGroup B (signatureSpace g).group.subtype where
  toFun k := ⟨UnitaryBlocks.action g k.val, k.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' k l := Subtype.ext (map_mul (UnitaryBlocks.action g) k.val l.val)

theorem forget_onto : Function.Surjective (forget B) := by
  intro k
  obtain ⟨y, hy⟩ := action_onto g k.val
  have he : y ∈ Lines B := by
    change (UnitaryBlocks.action g y).val ∈ (diag B).range
    rw [hy]
    exact k.property
  exact ⟨⟨y, he⟩, Subtype.ext hy⟩

theorem forget_plain (hg : g.1 = false) : Function.Bijective (forget B) := by
  refine ⟨?_, forget_onto B⟩
  intro y z h
  exact Subtype.ext ((action_plain hg).1 (congrArg Subtype.val h))

theorem scalar_plain (hg : g.1 = false) (y : group g) : scalar g y = 1 := by
  simpa only [Phase, hg, Bool.false_eq_true, ite_false] using phase_eq y

variable {s : Signs}

def flip (B : Basis (Fin n) ℂ (V (true, s))) : Lines B :=
  ⟨signFlip s, by
    have he : linear (true, s) (signFlip s) = 1 := (automorphism (true, s)).map_one
    exact ⟨1, (map_one _).trans he.symm⟩⟩

theorem forget_flip (B : Basis (Fin n) ℂ (V (true, s))) : forget B (flip B) = 1 :=
  Subtype.ext (Subtype.ext (automorphism (true, s)).map_one)

end Sheet

namespace UnitaryFrame
open Sheet

variable {n : ℕ} {g : GroupLabel} {x : Marked n} {B : Basis (Fin n) ℂ (V g)}
  (h : x.UnitaryFrame (signatureSpace g) B)

def plainEquiv (hg : g.1 = false) : x.torus true ≃* Sheet.Lines B :=
  h.unitaryEquiv.trans (MulEquiv.ofBijective (Sheet.forget B) (forget_plain B hg)).symm

theorem plain_action (hg : g.1 = false) (z : x.torus true) :
    Sheet.forget B (h.plainEquiv hg z) = h.unitaryEquiv z :=
  (MulEquiv.ofBijective (Sheet.forget B) (forget_plain B hg)).apply_symm_apply _

theorem plain_apply (hg : g.1 = false) (z : x.torus true) (i : Fin n) :
    projection g (h.plainEquiv hg z).val *ᵥ B i = values z i • B i := by
  change (Sheet.forget B (h.plainEquiv hg z)).val.val (B i) = _
  rw [h.plain_action hg, h.unitary_apply]

end UnitaryFrame

end BMSZ.Counting.Symmetric.Marked
