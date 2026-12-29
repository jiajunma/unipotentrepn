import CombUnipotent.Symmetric.MarkedSignatureSubgroup

/-!
# The actual inverse image on the determinant sheet

Reading the underlying automorphism on the numbered lines gives the
ordinary diagonal point. Keep the phase of the original group element.
The two projections agree on determinants, including the empty product.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.UnitaryFrame
open Module Frame Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature
open scoped Matrix

variable {n : ℕ} {s : Signs} {x : Marked n}
  {B : Basis (Fin n) ℂ (V (true, s))} (h : x.UnitaryFrame (signatureSpace (true, s)) B)

def base : Sheet.Lines B →* x.torus true :=
  h.unitaryEquiv.symm.toMonoidHom.comp (Sheet.forget B)

theorem base_action (k : Sheet.Lines B) : h.unitaryEquiv (h.base k) = Sheet.forget B k :=
  h.unitaryEquiv.apply_symm_apply _

theorem base_onto : Function.Surjective h.base :=
  h.unitaryEquiv.symm.surjective.comp (Sheet.forget_onto B)

theorem det_base (k : Sheet.Lines B) :
    x.determinant (h.base k) = LinearEquiv.det (Sheet.linear (true, s) k.val) := by
  rw [← h.unitary_det, h.base_action]
  rfl

def readCover : Sheet.Lines B →* x.detCover where
  toFun k := ⟨(h.base k, k.val.val.2), by
    apply Units.ext
    change scalar (true, s) k.val ^ 2 = (x.determinant (h.base k) : ℂ)
    rw [h.det_base]
    exact action_phase rfl k.val⟩
  map_one' := Subtype.ext (Prod.ext (map_one h.base) rfl)
  map_mul' k l := Subtype.ext (Prod.ext (map_mul h.base k l) rfl)

theorem read_project (k : Sheet.Lines B) : Det.project x (h.readCover k) = h.base k := rfl

theorem read_phase (k : Sheet.Lines B) :
    Det.phase x (h.readCover k) = scalar (true, s) k.val := rfl

theorem read_flip : h.readCover (Sheet.flip B) = Det.deck x := by
  refine Det.ext ?_ rfl
  change h.unitaryEquiv.symm (Sheet.forget B (Sheet.flip B)) = 1
  rw [Sheet.forget_flip, map_one]

theorem read_bijective : Function.Bijective h.readCover := by
  constructor
  · intro k l he
    have hb := congrArg (Det.project x) he
    rw [h.read_project, h.read_project] at hb
    have ha := congrArg h.unitaryEquiv hb
    rw [h.base_action, h.base_action] at ha
    exact Subtype.ext (Sheet.ext (congrArg (fun t ↦ t.val.val) ha) (congrArg (Det.phase x) he))
  · intro g
    obtain ⟨k, hk⟩ := h.base_onto (Det.project x g)
    rw [← h.read_project] at hk
    rcases Det.fiber hk.symm with he | he
    · exact ⟨k, he.symm⟩
    · exact ⟨Sheet.flip B * k, by rw [map_mul, h.read_flip, ← he]⟩

def coverEquiv : x.detCover ≃* Sheet.Lines B :=
  (MulEquiv.ofBijective h.readCover h.read_bijective).symm

theorem read_cover (g : x.detCover) : h.readCover (h.coverEquiv g) = g :=
  h.coverEquiv.symm_apply_apply _

theorem cover_action (g : x.detCover) :
    Sheet.forget B (h.coverEquiv g) = h.unitaryEquiv (Det.project x g) := by
  rw [← h.base_action, ← h.read_project, h.read_cover]

theorem cover_apply (g : x.detCover) (i : Fin n) :
    projection (true, s) (h.coverEquiv g).val *ᵥ B i = values (Det.project x g) i • B i := by
  change (Sheet.forget B (h.coverEquiv g)).val.val (B i) = _
  rw [h.cover_action, h.unitary_apply]

theorem cover_phase (g : x.detCover) :
    scalar (true, s) (h.coverEquiv g).val = Det.phase x g := by
  rw [← h.read_phase, h.read_cover]

theorem cover_deck : (h.coverEquiv (Det.deck x)).val = signFlip s := by
  have hf : h.coverEquiv (Det.deck x) = Sheet.flip B :=
    h.read_bijective.1 ((h.read_cover _).trans h.read_flip.symm)
  rw [hf]
  rfl

end BMSZ.Counting.Symmetric.Marked.UnitaryFrame
