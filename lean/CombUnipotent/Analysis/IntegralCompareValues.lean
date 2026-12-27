import CombUnipotent.Analysis.IntegralCompareBalance

/-! # Independence of the good filtration for equivariant additive invariants -/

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

theorem portion_zero (k : ℤ) (hk : F.compare G ha k = ⊥) :
    portion C ha hF hG k = 0 := by
  have : Subsingleton (F.compare G ha k) := by
    exact ⟨fun x y ↦ Subtype.ext ((show x.val = 0 from hk.le x.prop).trans
      (show y.val = 0 from hk.le y.prop).symm)⟩
  exact (C.zero (compare_stable ha hF hG k).restrict).2

theorem portion_full (vf : C.valid hF.compact) (k : ℤ) (hk : F.compare G ha k = ⊤) :
    portion C ha hF hG k = C.value hF.compact :=
  (Associated.full (compare_stable ha hF hG k) hk vf).symm

include ha in
theorem value_eq (vf : C.valid hF.compact) (vg : C.valid hG.compact) :
    C.value hF.compact = C.value hG.compact := by
  obtain ⟨m,hm⟩ := compare_top hF hG ha
  obtain ⟨n,hn⟩ := compare_top hG hF ha.symm
  have e := balance_const C ha hF hG vf vg m (-n-1)
  unfold balance at e
  rw [portion_full C ha hF hG vf _ hm,portion_zero C ha.symm hG hF _ (compare_bottom hm),
    add_zero,portion_zero C ha hF hG _ (compare_bottom hn),zero_add,
    show -(-n-1)-1 = n by omega,portion_full C ha.symm hG hF vg _ hn] at e
  exact e

/-- Any two admissible good filtrations of one representation yield
the same additive equivariant cycle. -/
theorem Good.independent [SeparatingDual ℂ X]
    (vf : C.valid hF.compact) (vg : C.valid hG.compact) :
    C.value hF.compact = C.value hG.compact :=
  value_eq C (hF.act_eq hG) hF hG vf vg

end BMSZ.Analysis.SectionTen.Moment.Layers
