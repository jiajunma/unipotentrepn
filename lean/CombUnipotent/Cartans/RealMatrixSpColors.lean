import CombUnipotent.Cartans.RealMatrixSpSignature

/-! # Reading compact phases on the actual spectrum -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

def hasPhase (i : R.Weight) (c : ℂ) : Prop := C.L (R.weights i) = c • R.weights i

theorem phase_partner {i : R.Weight} {c : ℂ} (h : R.hasPhase i c) :
    R.hasPhase (R.partner i) (conj c) := by
  have hv : R.op.HasEigenvector i.val (R.weights i) := by
    rw [R.weights_eq]; exact R.adapted_eigen i
  have hx : R.op.HasEigenvector (R.partner i).val (K C (R.weights i)) :=
    ⟨mem_eigenspace_iff.mpr (R.K_weight hv),K_ne hv.2⟩
  obtain ⟨z,hz⟩ := proportional R.simple hx (R.weights_eigen (R.partner i))
  have he : C.L (K C (R.weights i)) = conj c • K C (R.weights i) := by
    unfold K
    rw [← C.comm,show C.L (R.weights i) = _ from h,map_smul,map_smulₛₗ,show C.L (R.weights i) = _ from h]
  unfold hasPhase
  rw [hz,map_smul,he,smul_comm]

theorem phase_eq {i : R.Weight} {u v : ℂ}
    (hu : R.hasPhase i u) (hv : R.hasPhase i v) : u = v :=
  smul_left_injective ℂ (R.weights.ne_zero i) (hu.symm.trans hv)

def color (i : R.Weight) : ℂ :=
  if i.val.re = 0 ∧ C.d = 1 ∧ R.hasPhase i 1 then 1 else -1

theorem color_partner (i : R.Weight) : R.color (R.partner i) = R.color i := by
  have he : R.hasPhase (R.partner i) 1 ↔ R.hasPhase i 1 :=
    ⟨fun h ↦ by simpa only [R.partner_sq,map_one] using R.phase_partner h,
     fun h ↦ by simpa only [map_one] using R.phase_partner h⟩
  simp [color,he,R.partner_val]

theorem color_bar (i : R.Weight) : R.color (R.bar i) = R.color i := by
  by_cases h : i.val.re = 0
  · rw [(R.compact_weight i).mpr h,R.color_partner]
  · simp [color,h,R.bar_val]

/-- Only a signed orbit index for use with Change.parts. The frame below
determines the actual real structure, which can square to -1. -/
def orbitIndex : FormData R.Weight where
  partner := R.partner
  real := R.bar
  partner_sq := R.partner_sq
  real_sq := R.bar_sq
  commute := R.commute
  b _ := 1
  j := R.color
  b_sq _ := one_mul _
  j_sq i := by unfold color; split <;> simp
  b_partner _ := rfl
  j_partner := R.color_partner
  b_real _ := rfl
  j_real := R.color_bar

theorem orbit_color (i : R.Weight) : R.orbitIndex.sign i = R.color i := by
  simp [FormData.sign,orbitIndex]

end Element

end BMSZ.Counting.RealMatrix.Regular
