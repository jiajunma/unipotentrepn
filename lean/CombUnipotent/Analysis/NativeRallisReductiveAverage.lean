import CombUnipotent.Analysis.NativeRallisReductiveCofinal
import CombUnipotent.Analysis.NativeRallisSourceLower
import CombUnipotent.Analysis.NativeRallisSourceTranslate

/-! # A Hilbert seminorm from the right Haar measure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : G →* (E →L[ℂ] E)}

def ExactCost (d : Geometry M K) (π : G →* (E →L[ℂ] E)) (q : Seminorm ℂ E) : Prop :=
  ∃ m : ℕ, ∀ g x, q (π g x) ≤ (d.radius.cost g)^m * q x

theorem compact_cost (d : Geometry M K) (k : K) : d.radius.cost k.val = 1 := by
  rw [Length.cost,d.fixed,Real.exp_zero]

theorem ExactCost.isometry {q : Seminorm ℂ E} (h : ExactCost d π q) (k : K) (x : E) :
    q (π (K.subtype k) x) = q x := by
  obtain ⟨m,hm⟩ := h
  have hb (l : K) (v : E) : q (π l.val v) ≤ q v := by
    simpa only [compact_cost d l, one_pow, one_mul] using hm l.val v
  refine le_antisymm (hb k x) ?_
  have he := hb k⁻¹ (π k.val x)
  rw [Subgroup.coe_inv,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at he
  exact he

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

abbrev dg (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  (Measure.haar (G := G)).inv

theorem weighted_norm (a : CW d π)
    (p : Seminorm ℂ E) (hp : Continuous p) (hJ : HasForm p) :
    ∃ (q : BMSZ.Howe.Scale.Controlled π), HasForm q.p ∧ ExactCost d π q.p ∧
      ∃ m, Average (dg G) d.radius.cost π m p q.p := by
  obtain ⟨m,q,hq,hF,h⟩ := average (d.radius.weight (dg G)) a.strong hp hJ (a.growth p hp)
  have hb (g x) : q (π g x) ≤ (d.radius.cost g)^m * q x :=
    h.bound d.radius.pos g _ (d.radius.lower g) (fun y ↦ d.radius.mul y g) x
  exact ⟨⟨q,hq,fun g ↦ (d.radius.cost g)^m,fun g ↦ pow_pos (d.radius.pos g) _,
    d.radius.continuous_cost.pow _,hb⟩,hF,⟨m,hb⟩,m,h⟩

variable [SecondCountableTopology G]

theorem improved_norm (a : CW d π)
    (p : BMSZ.Howe.Scale.Controlled π) (hJ : HasForm p.p) :
    ∃ (q : BMSZ.Howe.Scale.Controlled π), HasForm q.p ∧ ExactCost d π q.p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, p.p x ≤ C * q.p x := by
  obtain ⟨q,hq,hc,m,h⟩ := weighted_norm a p.p p.cont hJ
  exact ⟨q,hq,hc,h.lower (d.radius.weight (dg G)) p⟩

end BMSZ.Analysis.OpenCell.Reductive
