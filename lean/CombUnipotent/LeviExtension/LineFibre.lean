import CombUnipotent.LeviExtension.LineEvaluation

/-! # Evaluation onto the full fibre at the chosen parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Columns CompactLift
namespace LocalEvaluation

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y) {A : Submodule Plane Y}

variable (hk : Stable E.ρ A) (hd : Preserves E.D A)

def atZero : Y →ₗ[ℂ] (X ⧸ (E.lattice hk hd).z.range) :=
  (E.lattice hk hd).z.range.mkQ.comp E.e

theorem atZero_lie (a : Q.g) (y : Y) :
    E.atZero hk hd (E.D a y) = (E.lattice hk hd).fibre.D a (E.atZero hk hd y) := by
  have h := HC.projection (E.lattice hk hd).central.range
  rw [atZero,LinearMap.comp_apply,E.lie,h.lie]
  rfl

theorem fibre_onto (h : Submodule.span Scalars (Set.range E.e) = ⊤) :
    Function.Surjective (E.atZero hk hd) := by
  let L := E.lattice hk hd
  let q := L.z.range.mkQ
  intro x
  obtain ⟨v,rfl⟩ := L.z.range.mkQ_surjective x
  have hv : v ∈ Submodule.span Scalars (Set.range E.e) := h.symm ▸ Submodule.mem_top
  change ∃ y, E.atZero hk hd y = q v
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y,rfl⟩ := h
    exact ⟨y,rfl⟩
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨u+w,by rw [map_add,hu,hw,map_add]⟩
  | smul r x _ hx =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨c,w,hw⟩ := (L.localAxis (E.closed hk hd) (E.parameter_action hk hd)).residue r
    have hq : q (L.z (w • x)) = 0 := by
      rw [show q = L.z.range.mkQ from rfl,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨_,rfl⟩
    exact ⟨c • u,by rw [map_smul,hu,hw,map_add,map_smul,hq,add_zero]⟩

end LocalEvaluation
end BMSZ.Theory.LeviExtension
