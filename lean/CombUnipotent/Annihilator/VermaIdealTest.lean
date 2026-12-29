import CombUnipotent.Annihilator.VermaIdealLayer
import CombUnipotent.Annihilator.IdealImageKernel
import CombUnipotent.Annihilator.OrbitInput

/-! # An equivalent Verma quotient test at arbitrary infinitesimal character
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

open Composition

theorem head_ideal_test (η : B.Weight) (a : D.U)
    (ha : ∀ x, (Z.obj η).d a x ∈ idealImage (Z.obj η) (Y.obj (Z.label η)).ann) :
    a ∈ (Y.obj (Z.label η)).ann := by
  obtain ⟨w, _, hker, hw⟩ := (Z.quotient η).2
  let p := PBW.onVector (Z.obj η) (Z.generator η)
  let q := PBW.onVector (Y.obj (Z.label η)) w
  have hle : LinearMap.ker p ≤ LinearMap.ker q := by
    intro b hb
    apply hker
    rw [← Z.kernel η]
    exact hb
  have hi := ideal_to_kernel (Z.obj η) (Y.obj (Z.label η)).ann (Y.obj (Z.label η))
    p q (Z.generator η) w (fun _ ↦ rfl) (fun _ ↦ rfl) (Z.cyclic η)
    (fun _ h ↦ mem.mp h)
  refine mem.mpr (fun x ↦ ?_)
  obtain ⟨b, rfl⟩ := hw x
  obtain ⟨r, hr, he⟩ := hi (ha (p b))
  have hep : p (a * b) = p r := by
    rw [he]
    change (Z.obj η).d (a * b) (Z.generator η) = (Z.obj η).d a (p b)
    rw [map_mul, mul_apply_eq_comp]
    rfl
  have hq : a * b - r ∈ LinearMap.ker q := hle (show a * b - r ∈ LinearMap.ker p by
    rw [LinearMap.mem_ker, map_sub, hep, sub_self])
  rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.mp hr, sub_zero] at hq
  change (Y.obj (Z.label η)).d (a * b) w = 0 at hq
  rw [map_mul, mul_apply_eq_comp] at hq
  exact hq

theorem ideal_iff_verma_quotient (c : Central R) {ν : B.Weight} {J : TwoSidedIdeal D.U}
    (h : PrimitiveAt (c.χ ν) J) :
    (∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = J) ↔
      ∃ η, ∀ a, (∀ x, (Z.obj η).d a x ∈ idealImage (Z.obj η) J) → a ∈ J := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, Z.head_ideal_test (w.val ν)⟩
  · rintro ⟨η, ha⟩
    exact Z.ideal_of_verma_quotient c h ha

end BMSZ.Counting.Continuation.AV.Standards
