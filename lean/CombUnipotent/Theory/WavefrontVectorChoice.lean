import CombUnipotent.Theory.WavefrontNullDeterminant

/-! # The determinant twist preserves smoothness of vector sections -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

theorem order_choice (δ : Bool) {f : U.G → ℂ} {n : ℕ}
    (h : Extension.order {d | Direction d} f n) :
    Extension.order {d | Direction d} (fun g ↦ choice U δ g * f g) n := by
  have hc : Continuous (choice U δ) := (Weak.unit U δ).cont
  induction n generalizing f with
  | zero => exact hc.mul h
  | succ n ih =>
    refine ⟨hc.mul h.1,fun d hd ↦ ?_⟩
    obtain ⟨a,ha,hg⟩ := h.2 d hd
    refine ⟨_,ih ha,fun g ↦ ?_⟩
    simp only [map_mul,direction_choice δ hd,mul_one]
    exact (hg g).const_mul _

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π π' : A.G →* (E →L[ℂ] E)}

theorem Normalized.det (δ : Bool) {f : U.G → E} (hf : Normalized u ψ π f)
    (hp : ∀ g x, π' g x = choice A δ g • π g x) :
    Normalized u ψ π' (fun y ↦ choice U δ y • f y) where
  smooth l n := by
    simp only [map_smul,smul_eq_mul]
    exact order_choice δ (hf.smooth l n)
  small t y := by
    rw [map_mul,show choice U δ t.val⁻¹ = 1 from small_choice u δ t⁻¹,one_mul,
      smul_comm,hf.small]
  middle g y := by
    rw [hp,map_mul,middle_choice,map_smul,smul_smul,← mul_assoc,← map_mul,
      mul_inv_cancel,map_one,one_mul,hf.middle]

end BMSZ.Theory.WavefrontRow
