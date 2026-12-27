import CombUnipotent.Theory.SectionFlagAction
import CombUnipotent.Theory.SectionRestrict
import CombUnipotent.Theory.CentralDet

/-! # The determinant kernel is open and meets every coset with nontrivial residual determinant -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

open Analysis.OpenCell.Compact (Direction)
variable [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
    {δ : G →* ℂ} {χ : M →* ℂ} {Q : Subgroup G} {r : Q → M}

/-- A chart for the determinant-one subgroup in the original group. -/
structure Kernel (i : H →* G) (δ : G →* ℂ) : Prop where
  embedding : IsEmbedding i
  range : ∀ a, δ a = 1 ↔ ∃ b, i b = a
  continuous : Continuous δ
  square : ∀ a, δ a * δ a = 1

def lines (G : Type) [Group G] [TopologicalSpace G] : Set (ℝ → G) :=
  {d | Direction d}

namespace Kernel
variable (k : Kernel i δ)
include k

theorem openMap : IsOpenMap i := by
  have e : Set.range i = {a | δ a ≠ -1} := by
    ext a
    change (∃ b, i b = a) ↔ δ a ≠ -1
    rw [← k.range]
    rcases mul_self_eq_one_iff.mp (k.square a) with h|h <;> norm_num [h]
  have he : IsOpen (Set.range i) := by
    rw [e]
    exact isOpen_ne_fun k.continuous continuous_const
  exact k.embedding.isInducing.isOpenMap he

theorem directions : Directions i (lines H) (lines G) := by
  refine ⟨k.embedding.continuous,k.openMap,?_,?_⟩
  · intro d hd
    change Direction d at hd
    exact ⟨k.embedding.continuous.comp hd.cont,by simp [hd.zero],
      fun a b ↦ by simp [hd.add]⟩
  intro d hd
  change Direction d at hd
  have h (t : ℝ) : δ (d t) = 1 := by
    rw [← add_halves t,hd.add,map_mul,k.square]
  choose w hw using fun t ↦ (k.range _).mp (h t)
  refine ⟨w,?_,funext hw⟩
  refine ⟨k.embedding.continuous_iff.mpr ((funext hw : i ∘ w = d).symm ▸ hd.cont),?_,?_⟩
  · apply k.embedding.injective
    rw [hw,hd.zero,map_one]
  · intro a b
    apply k.embedding.injective
    rw [hw,hd.add,map_mul,hw,hw]

theorem covers (q : Q) (hq : δ q.val = -1) : Covers Q i := by
  intro a
  rcases mul_self_eq_one_iff.mp (k.square a) with h|h
  · obtain ⟨x,hx⟩ := (k.range a).mp h
    exact ⟨1,x,by rw [hx,Subgroup.coe_one,one_mul]⟩
  have ht : δ (q.val⁻¹ * a) = 1 := by
    rw [map_mul,h,← hq,← map_mul,inv_mul_cancel,map_one]
  obtain ⟨x,hx⟩ := (k.range _).mp ht
  exact ⟨q,x,by rw [hx,mul_inv_cancel_left]⟩

theorem covers_of_residual (f : FlagAction Q r δ χ)
    (hr : Function.Surjective r) (hn : ∃ m, χ m = -1) : Covers Q i := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨q,rfl⟩ := hr m
  exact k.covers q ((f.residual q).trans hm)

end Kernel
end SmoothInduction

end BMSZ.Theory
