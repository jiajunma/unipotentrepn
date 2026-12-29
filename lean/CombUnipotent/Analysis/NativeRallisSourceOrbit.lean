import CombUnipotent.Analysis.NativeRallisSourceLower
import CombUnipotent.Analysis.NativeRallisSourceHeight

/-! # Averaged Hilbert seminorms on the real covers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive NativeCoordinates MeasureTheory StarExact OpenCell.Induction

variable {A : ClassicalGroup}

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

def ExactCost (π : A.G →* (E →L[ℂ] E)) (q : Seminorm ℂ E) : Prop :=
  ∃ m : ℕ, ∀ g x, q (π g x) ≤ (factor A g)^m * q x

theorem ExactCost.isometry {q : Seminorm ℂ E} (h : ExactCost π q) (k : A.native.K) (x : E) :
    q (π (A.native.K.subtype k) x) = q x := by
  obtain ⟨m,hm⟩ := h
  have hb (l : A.native.K) (v : E) : q (π l.val v) ≤ q v := by
    simpa only [compact_factor l, one_pow, one_mul] using hm l.val v
  refine le_antisymm (hb k x) ?_
  have he := hb k⁻¹ (π k.val x)
  rw [Subgroup.coe_inv,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at he
  exact he

theorem weighted_norm (a : SmoothModerate A π)
    (p : Seminorm ℂ E) (hp : Continuous p) (hJ : HasForm p) :
    ∃ (q : BMSZ.Howe.Scale.Controlled π), HasForm q.p ∧ ExactCost π q.p ∧
      ∃ m, Average A.dg (height (matrixAction A)) π m p q.p := by
  have := A.right
  obtain ⟨k,r,hr,hg⟩ := in_matrix (standard A) a.growth p hp
  obtain ⟨m,q,hq,hF,h⟩ := average (matrixWeight A) a.strong hp hJ
    ⟨k,r,hr,fun g x ↦ (hg g x).trans_eq (mul_comm _ _)⟩
  have hb (g x) : q (π g x) ≤ (factor A g)^m * q x :=
    h.bound (matrixWeight A).pos g _ (factor_one g) (fun y ↦ translate_height y g) x
  exact ⟨⟨q,hq,fun g ↦ (factor A g)^m,fun g ↦ pow_pos (one_pos.trans_le (factor_one _)) _,
    (factor_cont A).pow _,hb⟩,hF,⟨m,hb⟩,m,h⟩

theorem improved_norm (a : SmoothModerate A π)
    (p : BMSZ.Howe.Scale.Controlled π) (hJ : HasForm p.p) :
    ∃ (q : BMSZ.Howe.Scale.Controlled π), HasForm q.p ∧ ExactCost π q.p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, p.p x ≤ C * q.p x := by
  obtain ⟨q,hq,hc,m,h⟩ := weighted_norm a p.p p.cont hJ
  exact ⟨q,hq,hc,h.lower (matrixWeight A) p⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
