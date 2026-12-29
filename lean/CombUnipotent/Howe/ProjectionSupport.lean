import CombUnipotent.Howe.ProjectionEstimate
import CombUnipotent.Theory.OrbitFrameReading

/-!
# Recovering a marked subcycle from the open points of its support

Every nonzero coefficient of the prediction is one and distinct
markings in its support have distinct signed diagrams. A lower
test at the underlying points therefore suffices, even if no
marking or multiplicity is supplied by that test.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult

variable {v c : MarkedCycle}

theorem weak_point (hc : MultiplicityFree c) {x : MarkedPoint}
    (hx : x ∈ c.support) : MYD.forget c (forgetPoint x) = 1 := by
  rw [MYD.forget,Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply' _ _ Set.Subset.rfl hc.inj hx,
    hc.one x hx]

theorem determined_by_points (hc : MultiplicityFree c) (hv : 0 ≤ v) (e : v ≤ c)
    (h : ∀ i : SYD.Point, 0 < MYD.forget c i → 0 < MYD.forget v i) : v = c := by
  have hd := hc.of_le e hv
  have sub : v.support ⊆ c.support := by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (ne_of_gt ((support_positive hv hi).trans_le (e i)))
  refine le_antisymm e fun x ↦ ?_
  by_cases hx : x ∈ c.support
  · have hs : forgetPoint x ∈ (MYD.forget v).support :=
      Finsupp.mem_support_iff.mpr (h _ (by rw [weak_point hc hx]; exact zero_lt_one)).ne'
    rw [MYD.forget,Finsupp.lmapDomain_apply] at hs
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    have : y = x := hc.inj (sub hy) hx he
    subst y
    rw [hd.one x hy,hc.one x hx]
  rw [Finsupp.notMem_support_iff.mp hx]
  exact hv x

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ys : DualPart}
  {O : OrbitRanks V ys} {E : Type} [AddCommGroup E] [Module (Poly V) E]
  [Module ℂ E] [IsScalarTower ℂ (Poly V) E] [Module.Finite (Poly V) E]

theorem point_iff (h : O.reads E (MYD.forget v)) (j : SYD.Point) :
    0 < MYD.forget v j ↔
      j ∈ O.points ∧ Moment.point (O.matrix j) ∈ Module.support (Poly V) E := by
  refine ⟨fun hj ↦ ?_,fun ⟨a,b⟩ ↦ O.positive h a b⟩
  obtain ⟨n,_,_,he⟩ := h
  rw [he,OrbitRanks.weak,sum_apply] at hj
  obtain ⟨k,hk,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.ne'
  have : k = j := by
    by_contra he'
    exact hn (Finsupp.single_eq_of_ne (Ne.symm he'))
  subst k
  refine ⟨hk,?_⟩
  by_contra ha
  have hz := layer_rank_zero E (O.vanish j hk) ha
  exact hn (by simp [hz])

theorem support_iff (hc : MultiplicityFree c) (hv : 0 ≤ v) (e : v ≤ c)
    (h : O.reads E (MYD.forget v)) :
    v = c ↔ ∀ j : SYD.Point, 0 < MYD.forget c j →
      j ∈ O.points ∧ Moment.point (O.matrix j) ∈ Module.support (Poly V) E := by
  simp_rw [← point_iff h]
  exact ⟨fun e i hi ↦ by rwa [e],determined_by_points hc hv e⟩

end BMSZ.Theory.Paper.Howe
