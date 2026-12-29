import CombUnipotent.Orbit.NeutralTriple

/-! # The neutral, raising and lowering operators of a complex triple

These equations include the zero representation. On the space of
linear maps between two triples the action is the difference of the
actions on the target and the source. A map annihilated by the raising
operator for this action intertwines the two given raising operators.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure Triple (V : Type*) [AddCommGroup V] [Module ℂ V] where
  H : Module.End ℂ V
  E : Module.End ℂ V
  F : Module.End ℂ V
  ef : ∀ x, E (F x) - F (E x) = H x
  he : ∀ x, H (E x) - E (H x) = (2 : ℂ) • E x
  hf : ∀ x, H (F x) - F (H x) = (-2 : ℂ) • F x

theorem triple_or_trivial (A : Triple V) :
    IsSl2Triple A.H A.E A.F ∨ (A.H = 0 ∧ A.E = 0 ∧ A.F = 0) :=
  BMSZ.Orbit.triple_or_zero A.ef A.he A.hf

def ofTriple {H E F : Module.End ℂ V} (h : IsSl2Triple H E F) : Triple V where
  H := H
  E := E
  F := F
  ef x := DFunLike.congr_fun (show E * F - F * E = H from h.lie_e_f) x
  he x := DFunLike.congr_fun (show H * E - E * H = (2 : ℂ) • E from h.lie_h_e_smul ℂ) x
  hf x := by
    have u : H * F - F * H = -((2 : ℂ) • F) := h.lie_lie_smul_f ℂ
    rw [neg_smul]
    exact DFunLike.congr_fun u x

def difference (a : Module.End ℂ V) (b : Module.End ℂ W) :
    Module.End ℂ (V →ₗ[ℂ] W) where
  toFun T := b.comp T - T.comp a
  map_add' T U := by ext x; simp; abel
  map_smul' c T := by ext x; simp [smul_sub]

theorem difference_apply (a : Module.End ℂ V) (b : Module.End ℂ W)
    (T : V →ₗ[ℂ] W) (x : V) : difference a b T x = b (T x) - T (a x) := rfl

theorem difference_zero (a : Module.End ℂ V) (b : Module.End ℂ W) (T : V →ₗ[ℂ] W) :
    difference a b T = 0 ↔ ∀ x, b (T x) = T (a x) := by
  simp only [LinearMap.ext_iff, difference_apply, LinearMap.zero_apply, sub_eq_zero]

theorem difference_bracket (a c : Module.End ℂ V) (b d : Module.End ℂ W)
    (T : V →ₗ[ℂ] W) (x : V) :
    (difference a b (difference c d T) - difference c d (difference a b T)) x =
      b (d (T x)) - d (b (T x)) - T (a (c x) - c (a x)) := by
  simp only [LinearMap.sub_apply, difference_apply, map_sub]
  abel

def onMaps (A : Triple V) (B : Triple W) : Triple (V →ₗ[ℂ] W) where
  H := difference A.H B.H
  E := difference A.E B.E
  F := difference A.F B.F
  ef T := by
    apply LinearMap.ext
    intro x
    rw [difference_bracket, B.ef, A.ef, difference_apply]
  he T := by
    apply LinearMap.ext
    intro x
    rw [difference_bracket, B.he, A.he, map_smul, LinearMap.smul_apply, difference_apply, smul_sub]
  hf T := by
    apply LinearMap.ext
    intro x
    rw [difference_bracket, B.hf, A.hf, map_smul, LinearMap.smul_apply, difference_apply, smul_sub]
end BMSZ.Counting.Neutral
