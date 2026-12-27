import CombUnipotent.Analysis.HeisenbergCanonical

/-! # Three factors on the open set of invertible position blocks -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Canonical
open Siegel

variable (E : Canonical l) (A : Coord l ≃L[ℝ] Coord l)

def upper : Endo l := A.symm.toContinuousLinearMap.comp E.b

def lower : Endo l := E.c.comp A.symm.toContinuousLinearMap

variable (ha : ∀ x, A x = E.a x)
include ha

theorem a_upper (x) : E.a (E.upper A x) = E.b x := by
  rw [← ha]
  exact A.apply_symm_apply _

theorem lower_adj : SelfAdj (E.lower A) := by
  intro x y
  have h := E.ac (A.symm x) (A.symm y)
  rw [← ha,← ha,A.apply_symm_apply,A.apply_symm_apply] at h
  exact h

theorem upper_adj : SelfAdj (E.upper A) := by
  intro x y
  have h := E.ac (E.upper A x) (E.upper A y)
  have h₁ := E.da x (E.upper A y)
  have h₂ := E.da y (E.upper A x)
  simp only [E.a_upper A ha] at h h₁ h₂
  rw [dot_comm _ y,dot_comm _ x,← h₁,← h₂,E.bd,h]

theorem diagonal_adj (p x) :
    dot (E.d p - E.c (E.upper A p)) (A x) = dot p x := by
  have h := E.ac (E.upper A p) x
  rw [E.a_upper A ha] at h
  rw [ha,show ∀ v w z : Coord l, dot (v-w) z = dot v z - dot w z by
    intros; simp [dot,sub_mul,Finset.sum_sub_distrib],h,E.da]

def factors : Model l ≃L[ℂ] Model l :=
  ((horizontal (E.upper A) (E.upper_adj A ha)).op.trans (HalfDensity.op A)).trans
    (lift (E.lower A) (E.lower_adj A ha)).op.symm

theorem factors_iso (u v) : pairing (E.factors A ha u) (E.factors A ha v) = pairing u v := by
  let H := horizontal (E.upper A) (E.upper_adj A ha)
  let V := lift (E.lower A) (E.lower_adj A ha)
  change pairing (V.undo.op (HalfDensity.op A (H.op u)))
    (V.undo.op (HalfDensity.op A (H.op v))) = _
  rw [V.undo.iso,HalfDensity.iso,H.iso]

theorem factors_cov (w : Point l) (u : Model l) :
    E.factors A ha (rho w u) = rho (E.point w) (E.factors A ha u) := by
  let H := horizontal (E.upper A) (E.upper_adj A ha)
  let V := lift (E.lower A) (E.lower_adj A ha)
  have hV : V.sym (E.point w) =
      ⟨A (w.q+E.upper A w.p),E.d w.p - E.c (E.upper A w.p),w.z⟩ := by
    have hl : E.lower A (E.a w.q + E.b w.p) = E.c w.q + E.c (E.upper A w.p) := by
      rw [map_add,← ha]
      change E.c (A.symm (A w.q)) + _ = _
      rw [A.symm_apply_apply]
      rfl
    simp only [V,lift_sym,point,E.blocks,hl,map_add,ha,E.a_upper A ha,add_sub_add_left_eq_sub]
  change V.op.symm (HalfDensity.op A (H.op (rho w u))) =
    rho _ (V.op.symm (HalfDensity.op A (H.op u)))
  apply V.op.injective
  rw [V.cov,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    H.cov,hV,show H.sym w = _ from horizontal_sym _ _ w]
  exact HalfDensity.cov _ _ _ _ (E.diagonal_adj A ha _)

def openLift : Implementer l where
  op := E.factors A ha
  sym := E.sym
  iso := E.factors_iso A ha
  cov := E.factors_cov A ha

end Canonical

end BMSZ.Analysis.Heisenberg
