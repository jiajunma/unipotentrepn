import CombUnipotent.Cartans.RealParameterNormalize

/-! # Signed coordinates for the ambient group of every Cartan table -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Diagonal Continuation
variable {xs : DualPart} {s : Analysis.Kind} {z : Signs} {G : Type} [Group G]

def goodHalf : Analysis.Kind → Bool
  | .B | .M => true
  | _ => false

abbrev Indices (xs : DualPart) (s : Analysis.Kind) := AxisB xs s ⊕ AxisG xs s

def allowed (xs : DualPart) (s : Analysis.Kind) (w : Cross (AxisB xs s) (AxisG xs s)) : Prop :=
  s = .D ∨ s = .Dstar → w ∈ Wreath.joint _ _

structure Coordinates (T : OrbitTable G) (D : G ≃* integralPair xs s) where
  read : T.ambient →* Cross (AxisB xs s) (AxisG xs s)
  inj : Function.Injective read
  range (w : Cross (AxisB xs s) (AxisG xs s)) : (∃ v, read v = w) ↔ allowed xs s w
  integral (g : G) : read (T.incl g) = CartanSp.restrict xs s (D g)

variable (h : DualOrbit xs (root s)) (i : Branch) (D : G ≃* integralPair xs s)
  (hz : Form xs s z)

def finite_coordinates : Coordinates (finiteTable h i D hz) D := by
  obtain ⟨p,q⟩ := z
  cases s with
  | B =>
    refine ⟨MonoidHom.id _, Function.injective_id, fun w ↦ ?_, fun g ↦ ?_⟩
    · exact iff_of_true ⟨w,rfl⟩ (by simp [allowed])
    · rfl
  | C =>
    refine ⟨MonoidHom.id _, Function.injective_id, fun w ↦ ?_, fun g ↦ rfl⟩
    exact iff_of_true ⟨w,rfl⟩ (by simp [allowed])
  | M =>
    refine ⟨MonoidHom.id _, Function.injective_id, fun w ↦ ?_, fun g ↦ rfl⟩
    exact iff_of_true ⟨w,rfl⟩ (by simp [allowed])
  | D =>
    refine ⟨(CartanD.crossD xs).subtype, Subtype.val_injective, fun w ↦ ?_, fun g ↦ rfl⟩
    simp [allowed, CartanD.crossD]
    exact ⟨fun ⟨v,hv⟩ ↦ (hv : v.val = w) ▸ v.property, fun hw ↦ ⟨⟨w,hw⟩,rfl⟩⟩
  | Cstar =>
    let U := undoPair (P := Bad.half (badDiagram h) true) (left_rank h)
      (changed xs .Cstar i) (AxisG xs .Cstar)
    refine ⟨U.toMonoidHom, U.injective, fun w ↦ ?_, fun g ↦ ?_⟩
    · exact iff_of_true (U.surjective w) (by simp [allowed])
    · exact Prod.ext (undo_half (P := Bad.half (badDiagram h) true)
        (left_rank h) rfl (changed xs .Cstar i) (D g).1) rfl
  | Dstar =>
    let U := undoPair (P := Bad.half (badDiagram h) true) (left_rank h)
      (changed xs .Dstar i) (AxisG xs .Dstar)
    refine ⟨U.toMonoidHom.comp (Wreath.joint _ _).subtype, U.injective.comp
      Subtype.val_injective, fun w ↦ ?_, fun g ↦ ?_⟩
    · exact (undo_range (P := Bad.half (badDiagram h) true) (left_rank h)
        (changed xs .Dstar i) w).trans (by simp [allowed])
    · exact Prod.ext (undo_half (P := Bad.half (badDiagram h) true)
        (left_rank h) rfl (changed xs .Dstar i) (D g).1) rfl

end BMSZ.Counting.RealTorus.Coherent.Signed
