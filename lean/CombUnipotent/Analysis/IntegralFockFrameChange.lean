import CombUnipotent.Analysis.IntegralFockScalarLine

/-! # Frame-independent criterion for the normalized dual pair -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg RootDensity Two CompactFrame
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {l : ℕ}

namespace Adapted
variable (F J : Adapted C l)

def reframe : Module.End ℝ (Phase l) :=
  realPart.comp <| ((J.e.symm.toLinearMap.comp F.e.toLinearMap).restrictScalars ℝ).comp inc

theorem reframe_vec (x : Phase l) : J.vec (F.reframe J x) = F.vec x :=
  J.recover (F.fixed x)

theorem reframe_compact : ∃ k : K l, ∀ x, U k x = F.reframe J x := by
  let a := LinearMap.toContinuousLinearMap (F.reframe J)
  have h : good a := by
    intro x
    constructor
    · change ‖F.reframe J x‖ = _
      have h := J.inner (F.reframe J x) (F.reframe J x)
      rw [F.reframe_vec,← F.inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    apply J.injective
    change J.vec (F.reframe J _) = J.vec (turn l (F.reframe J _))
    rw [F.reframe_vec,F.vec_turn,J.vec_turn,F.reframe_vec]
  let k := ContinuousLinearMap.isUnit_iff_bijective.mpr (good_bijective a h)
  exact ⟨⟨k.unit,h⟩,fun _ ↦ rfl⟩

theorem reframe_action (g : C.realGroup) (x : Phase l) :
    F.reframe J (F.act g x) = J.act g (F.reframe J x) := by
  apply J.injective
  rw [F.reframe_vec,F.act_vec,J.act_vec,F.reframe_vec]

theorem change_implementer :
    ∃ T : Implementer l, T.op (Vacuum.vector l) = Vacuum.vector l ∧
      ∀ x z, T.sym (point x z) = point (F.reframe J x) z := by
  obtain ⟨k,hk⟩ := F.reframe_compact J
  exact ⟨(oscillator l).atPoint k,action_fixed k,fun x z ↦ by rw [oscillator_point,hk]⟩

end Adapted

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank}
  {X : Defining s t} {Y : Defining a r}

def transport (T : Implementer l) (P : Oscillator G l) : Oscillator G l where
  atPoint g := (T.undo.trans (P.atPoint g)).trans T
  one u := by
    change T.op ((P.atPoint 1).op (T.op.symm u)) = _
    rw [P.one,T.op.apply_symm_apply]
  mul g h u := by
    change T.op ((P.atPoint (g*h)).op (T.op.symm u)) =
      T.op ((P.atPoint g).op (T.op.symm (T.op ((P.atPoint h).op (T.op.symm u)))))
    rw [P.mul,T.op.symm_apply_apply]
  strong u := T.op.continuous.comp (P.strong _)

theorem DualMotion.reframe (D : DualMotion X Y l)
    {P : Oscillator (G × H) l} (E : DualPair X Y P)
    {A : CompactLine X} {B : CompactLine Y} (hp : Normalized P A B) :
    ∃ T : Implementer l, T.op (Vacuum.vector l) = Vacuum.vector l ∧
      Implements D.basis X.data.rep Y.data.rep (transport T P) ∧
      Normalized (transport T P) A B := by
  obtain ⟨T,hv,ht⟩ := E.basis.change_implementer D.basis
  refine ⟨T,hv,?_,?_⟩
  · intro b x z
    let w := D.basis.reframe E.basis x
    have hw : E.basis.reframe D.basis w = x := by
      apply D.basis.injective
      rw [E.basis.reframe_vec,D.basis.reframe_vec]
    have hs : T.sym.symm (point x z) = point w z := by
      apply T.sym.injective
      rw [T.sym.apply_symm_apply,ht,hw]
    change T.sym ((P.atPoint b).sym (T.sym.symm (point x z))) = _
    rw [hs,E.implements,ht,E.basis.reframe_action,hw]
  intro g hg b hb
  change T.op ((P.atPoint (g,b)).op (T.op.symm (Vacuum.vector l))) = _
  rw [T.op.symm_apply_eq.mpr hv.symm,hp g hg b hb,map_smul,hv]

end BMSZ.Analysis.Symplectic
