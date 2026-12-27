import CombUnipotent.Analysis.HeisenbergLocal
import CombUnipotent.Analysis.HeisenbergReflect

/-! # Strong continuity after normalizing a projective family -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Canonical
open Siegel

open Topology
variable (G : Type*) [Group G] [TopologicalSpace G]

structure Action (l : ℕ) where
  e : G → Canonical l
  one : ∀ x, (e 1).act x = x
  mul : ∀ g h x, (e (g*h)).act x = (e g).act ((e h).act x)
  cont : ∀ x, Continuous fun g ↦ (e g).act x
  positive : ∀ g, ∃ S, (e g).Implements S ∧ S.Positive

namespace Action
variable {G} (F : Action G l)

def lift (g : G) : Implementer l := (F.positive g).choose

theorem pos (g : G) : (F.lift g).Positive := (F.positive g).choose_spec.2

theorem implements (g : G) : (F.e g).Implements (F.lift g) :=
  (F.positive g).choose_spec.1

theorem sym (g : G) (a : Point l) : (F.lift g).sym a = (F.e g).point a :=
  F.implements _ a

theorem sym_mul (g h : G) (a : Point l) :
    (F.lift (g*h)).sym a = (F.lift g).sym ((F.lift h).sym a) := by
  simp only [F.sym,point,F.mul,Prod.mk.eta]

theorem sym_one (a : Point l) : (F.lift 1).sym a = a := by
  rw [F.sym,point,F.one]

theorem one_op (u : Model l) : (F.lift 1).op u = u := by
  let S : Implementer l := ⟨ContinuousLinearEquiv.refl ℂ _,MulEquiv.refl _,fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩
  exact (F.lift 1).unique_pos S F.sym_one (F.pos 1) (S.positive_of_fixed rfl) u

theorem fixed (k : G) (hk : (F.lift k).UnitaryFrame) :
    (F.lift k).op (Vacuum.vector l) = Vacuum.vector l := by
  obtain ⟨S,he,h⟩ := (F.lift k).fixed_of_unitary hk
  rw [(F.lift k).unique_pos S (by rw [he]; intros; rfl) (F.pos k) (S.positive_of_fixed h),h]

theorem nonzero (g h : G) : ((F.lift h).trans (F.lift g)).value ≠ 0 :=
  (Implementer.normalize_eq _ (F.lift (g*h)) (fun a ↦ (F.sym_mul g h a).symm) (F.pos _)).1

theorem strong [IsTopologicalGroup G] [LocallyCompactSpace G] (u : Model l) :
    Continuous fun t ↦ (F.lift t).op u := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨U,ho,hg,L,hL,hc⟩ := local_lift (fun t ↦ F.e (t*g⁻¹))
    (fun x ↦ (F.cont x).comp (continuous_id.mul continuous_const)) g
      (by simp only [mul_inv_cancel,F.one,implies_true])
  let R (t : U) := (F.lift g).trans (L t)
  have hn (t : U) : (R t).value ≠ 0 ∧ ∀ v, (F.lift t).op v =
      ((↑‖(R t).value‖ : ℂ) / (R t).value) • (R t).op v := by
    refine (R t).normalize_eq _ ?_ (F.pos _)
    intro a
    change (L t).sym ((F.lift g).sym a) = _
    rw [hL t,← F.sym,← F.sym_mul,inv_mul_cancel_right]
  have hv : Continuous fun t ↦ (R t).value := by
    simp only [Implementer.value,pairing_wave]
    exact continuous_const.inner (wave_cont.comp (hc _))
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hg)
  rw [continuousOn_iff_continuous_domRestrict]
  have hu : Continuous (fun t ↦ (R t).op u) := hc _
  exact (((Complex.continuous_ofReal.comp hv.norm).div hv (fun t ↦ (hn t).1)).smul hu).congr
    (fun t ↦ ((hn t).2 u).symm)

end Action

end Canonical

end BMSZ.Analysis.Heisenberg
