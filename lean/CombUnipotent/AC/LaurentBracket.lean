import CombUnipotent.AC.LaurentEquiv

/-! # Compact differences in a fixed degree and the bracket upstairs -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

variable (a : G → Operator F 0) (X : I → Operator F 1)

theorem stable_piece (m : ℤ) : Stable (fun g ↦ (a g).op) (F.piece m) := by
  intro g x hx
  simpa only [add_zero] using (a g).raises m x hx

def onPiece (m : ℤ) (g : G) : End k (F.piece m) :=
  (a g).op.restrict (stable_piece a m g)

theorem atom_compact (m : ℤ) (g : G) (x : F.piece m) :
    atom F m (onPiece a m g x) = (a g).lift (atom F m x) := by
  apply Subtype.ext
  funext j
  change (if j = m then (a g).op x.val else 0) = (a g).op ((atom F m x).val (j-0))
  rw [sub_zero,atom_apply,apply_ite (a g).op,map_zero]

/-- Move a difference into the indicated coefficient space before
forming its Laurent monomial. No degree enlargement is allowed here. -/
theorem atom_delta (ha : Strict fun g ↦ (a g).op) (m : ℤ) (x : F.piece m)
    (hx : x.val ∈ delta fun g ↦ (a g).op) :
    atom F m x ∈ delta fun g ↦ (a g).lift := by
  apply maps_delta (atom_compact a m)
  have he (g : G) (y : F.piece m) :
      (F.piece m).subtype (onPiece a m g y) = (a g).op ((F.piece m).subtype y) := rfl
  have h := ha _ (stable_piece a m) x.val x.prop hx
  have hh := map_delta he
  rw [Submodule.range_subtype] at hh
  rw [← hh] at h
  obtain ⟨z,hz,hzx⟩ := h
  rwa [← show z = x from Subtype.ext hzx]

theorem lift_bracket (ha : Strict fun g ↦ (a g).op)
    (h : ∀ i j x, (X i).op ((X j).op x) - (X j).op ((X i).op x) ∈ delta fun g ↦ (a g).op)
    (i j : I) (u : F.rees) :
    (X i).lift ((X j).lift u) - (X j).lift ((X i).lift u) ∈ delta fun g ↦ (a g).lift := by
  induction u using Relative.induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | term m x =>
    rw [atom_lift,atom_lift,atom_lift,atom_lift,← map_sub]
    exact atom_delta a ha _ _ (h i j x.val)

end BMSZ.AC.Relative
