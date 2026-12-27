import CombUnipotent.Analysis.IntegralCompareExact

/-! # A conservation identity for values of opposite comparison pieces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

universe u
variable {V : Type*} {X : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable {H K D : Type*} [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H → X →L[ℂ] X}
variable {B : Type*} [AddCommGroup B] [PartialOrder B]
  (C : Associated.{u} (Poly V) K B) (ha : F.act = G.act)
  (hF : Good P i t F) (hG : Good P i t G)

def portion (k : ℤ) : B := C.value (compare_stable ha hF hG k).restrict

def balance (k : ℤ) : B :=
  portion C ha hF hG k + portion C ha.symm hG hF (-k-1)

variable (vf : C.valid hF.compact) (vg : C.valid hG.compact)
include vf vg

theorem balance_step (k : ℤ) :
    balance C ha hF hG k = balance C ha hF hG (k-1) := by
  have e := (C.short (v := (compare_stable ha hF hG (k-1)).restrict)
    (w := (compare_stable ha hF hG k).restrict)
    (t := ((compare_stable ha.symm hG hF (-k)).between
      (compare_stable ha.symm hG hF (-k-1))).modulo)
    (Submodule.inclusion (compare_le ha k)) (opposite ha k)
    (Submodule.inclusion_injective _) (opposite_onto ha k) (opposite_exact ha k)
    (fun _ _ ↦ rfl) (opposite_compact ha k hF hG)
    (Associated.of_inclusion vf _)).2.2
  have f := Associated.step vg (compare_stable ha.symm hG hF (-k))
    (compare_stable ha.symm hG hF (-k-1)) (compare_le ha.symm (-k))
  unfold balance portion
  rw [show -(k-1)-1 = -k by omega,e,f,add_assoc,add_comm _ (C.value
    (compare_stable ha.symm hG hF (-k-1)).restrict)]
  rfl

theorem balance_const (m n : ℤ) :
    balance C ha hF hG m = balance C ha hF hG n := by
  refine Int.inductionOn' (motive := fun j ↦ balance C ha hF hG m =
    balance C ha hF hG j) n m rfl ?_ ?_
  · intro j _ ih
    rw [balance_step C ha hF hG vf vg (j+1),add_sub_cancel_right]
    exact ih
  · intro j _ ih
    exact ih.trans (balance_step C ha hF hG vf vg j)

end BMSZ.Analysis.SectionTen.Moment.Layers
