import CombUnipotent.Theory.SectionKernel

/-! # The two open determinant cosets and smooth extension by zero -/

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
variable [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
    {δ : G →* ℂ}
open Analysis.OpenCell.Compact.Extension (order)

theorem order_left [IsTopologicalGroup H] {D : Set (ℝ → H)}
    {f : H → ℂ} {n : ℕ} (h : order D f n) (b : H) :
    order D (fun x ↦ f (b * x)) n := by
  induction n generalizing f with
  | zero => exact Continuous.comp h (continuous_const.mul continuous_id)
  | succ n ih =>
    refine ⟨h.1.comp (continuous_const.mul continuous_id),fun d hd ↦ ?_⟩
    obtain ⟨g,hg,he⟩ := h.2 d hd
    exact ⟨_,ih hg,fun x ↦ by simpa only [mul_assoc] using he (b * x)⟩

theorem order_zero (D : Set (ℝ → H)) (n : ℕ) :
    order D (fun _ ↦ 0) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ⟨continuous_const,fun _ _ ↦ ⟨_,ih,fun _ ↦ hasDerivAt_const _ _⟩⟩

namespace Kernel
variable (k : Kernel i δ)
include k

theorem even (x : H) : δ (i x) = 1 := (k.range _).mpr ⟨x,rfl⟩

theorem split {t : G} (h : δ t = -1) (a : G) :
    (∃ x, a = i x) ∨ ∃ x, a = i x * t := by
  rcases mul_self_eq_one_iff.mp (k.square a) with ha|ha
  · exact Or.inl (by obtain ⟨x,hx⟩ := (k.range _).mp ha; exact ⟨x,hx.symm⟩)
  have he : δ (a * t⁻¹) = 1 := by
    rw [map_mul,ha,← h,← map_mul,mul_inv_cancel,map_one]
  obtain ⟨x,hx⟩ := (k.range _).mp he
  exact Or.inr ⟨x,by rw [hx,inv_mul_cancel_right]⟩

theorem extend_smooth [IsTopologicalGroup G] [IsTopologicalGroup H]
    {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (F : G → E) (h : Smooth (lines H) (F ∘ i))
    (z : ∀ a, δ a ≠ 1 → F a = 0) : Smooth (lines G) F := by
  have c : Covers ⊤ i := fun a ↦ ⟨⟨a,Subgroup.mem_top _⟩,1,by simp⟩
  apply k.directions.smooth c
  intro a l n
  by_cases ha : δ a.val = 1
  · obtain ⟨b,hb⟩ := (k.range _).mp ha
    simpa only [Function.comp_def,map_mul,hb] using order_left (h l n) b
  · have ht (x : H) : F (a.val * i x) = 0 :=
      z _ (by rwa [map_mul,k.even,mul_one])
    simpa only [Function.comp_def,ht,map_zero] using order_zero (lines H) n

end Kernel
end SmoothInduction

end BMSZ.Theory
