import CombUnipotent.Theory.SiegelCharacterEndpoint
import CombUnipotent.Cartans.RealMatrixDetLine

/-! # A compact reflection in a symplectic real plane -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {x : V}

theorem phase_L (C : ClassicalSpace V) (x v : V) :
    C.L (phaseLine C x (-1) v) = phaseLine C (C.L x) (-1) (C.L v) := by
  rw [phaseLine_apply,phaseLine_apply,map_add,map_smul,hL]

theorem phase_twice (hx : C.h x x = 1) (v : V) :
    phaseLine C x (-1) (phaseLine C x (-1) v) = v := by
  rw [phaseLine_apply C x _ (phaseLine _ _ _ _),phaseLine_apply_h hx,phaseLine_apply,
    add_assoc,← add_smul]
  ring_nf
  simp

def reflect (C : ClassicalSpace V) (x : V) :=
  (phaseLine C x (-1)).comp (phaseLine C (C.L x) (-1))

theorem reflect_twice (hx : C.h x x = 1) (hp : C.h x (C.L x) = 0) (v : V) :
    reflect C x (reflect C x v) = v := by
  have hu := (hL C x x).trans hx
  simp only [reflect,LinearMap.comp_apply]
  rw [← phaseLine_comm hp (-1) (-1) (phaseLine _ _ _ _),phase_twice hu,phase_twice hx]

theorem compact_reflection [FiniteDimensional ℂ V] (hd : C.d = -1)
    (hx : C.h x x = 1) (hj : C.J x = x) (hp : C.h x (C.L x) = 0) :
    ∃ a : C.realGroup, a.val ∈ C.compactGroup ∧ a*a = 1 ∧ ∀ v, a.val v = reflect C x v := by
  have hu := (hL C x x).trans hx
  have hz : (-1:ℂ) * conj (-1:ℂ) = 1 := by simp
  obtain ⟨a,ha,he⟩ := realize (C := C) (reflect C x) (by
    intro v
    simp only [reflect,LinearMap.comp_apply,phaseLine_J,C.comm,hj,map_neg,map_one]) (by
    intro v
    simp only [reflect,LinearMap.comp_apply,phase_L,C.L_sq,hd,neg_one_smul,phaseLine_neg]
    exact phaseLine_comm hp _ _ _) (by
    intro v w
    simp only [reflect,LinearMap.comp_apply,phaseLine_iso hx hz,phaseLine_iso hu hz])
  refine ⟨a,ha,Subtype.ext (LinearEquiv.ext fun v ↦ ?_),he⟩
  change a.val (a.val v) = v
  rw [he,he,reflect_twice hx hp]

end BMSZ.Theory.SiegelLift
