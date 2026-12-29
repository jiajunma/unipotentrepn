import CombUnipotent.Theory.JAMSPathOperator

/-! # The infinitesimal operator under conjugation, scaling and translation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Theory.InducedUnitary
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped ContDiff

theorem path_operator_conjugate {G : Type} [Group G] {X : Action G} {c : ℝ → G} {D : X.V →L[ℂ] X.V}
    (hD : PathOperator X c D) (g : G) :
    PathOperator X (fun t ↦ g * c t * g⁻¹) ((operators X g).comp (D.comp (operators X g⁻¹))) := by
  intro v L
  simp only [map_mul]
  exact hD (operators X g⁻¹ v) (L.comp (operators X g))

theorem path_operator_translate {G : Type} [Group G] {X : Action G} [TopologicalSpace G] {c : ℝ →
    G} (hc : OpenCell.Compact.Direction c) {D : X.V →L[ℂ] X.V} (hD : PathOperator X c D) (u : ℝ) (v
    : X.V) (L : X.V →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (X.act (c t) v)) (L (X.act (c u) (D v))) u := by
  have h : HasDerivAt (fun t ↦ L (X.act (c u) (X.act (c t) v)))
      (L (X.act (c u) (D v))) 0 :=
    hD v (L.comp (operators X (c u)))
  have h' : HasDerivAt (fun t ↦ L (X.act (c u) (X.act (c t) v)))
      (L (X.act (c u) (D v))) (u - u) := by
    rw [sub_self]
    exact h
  have h'' := h'.comp_sub_const u u
  have heq : (fun t ↦ L (X.act (c u) (X.act (c (t - u)) v))) =
      (fun t ↦ L (X.act (c t) v)) := by
    funext t
    have ht : c u * c (t - u) = c t := by
      rw [← hc.add, add_comm, sub_add_cancel]
    calc
      L (X.act (c u) (X.act (c (t - u)) v)) =
          L (X.act (c u * c (t - u)) v) := by
            rw [map_mul] <;> rfl
      _ = L (X.act (c t) v) := by rw [ht]
  rw [← heq]
  exact h''

theorem generator_path_operator {G : Type} [Group G] {X : Action G} [TopologicalSpace G]
    [PolynormableSpace ℂ X.V] {c : ℝ → G} (hc : OpenCell.Compact.Direction c) {D : X.V →L[ℂ] X.V}
    (hD : PathOperator X c D) {n : ℕ} {f : Family} {m : G → Mat n} {d : f.U n →ₐ[ℂ] Module.End ℂ
    X.V} (hd : Differentiates m X d) (x : f.Lie n) (hx : ∀ i j, HasDerivAt (fun t ↦ m (c t) i j)
    (x.val i j) 0) :
    linearGenerator X d x = D.toLinearMap := by
  apply LinearMap.ext
  intro v
  exact weak_derivative_unique (n := n) X (fun t ↦ X.act (c t) v)
    (path_derivative hd c hc x hx v) (hD v)

theorem path_operator_smul {G : Type} [Group G] {X : Action G} {c : ℝ → G} {D : X.V →L[ℂ] X.V} (hD
    : PathOperator X c D) (a : ℝ) :
    PathOperator X (fun t ↦ c (a * t)) ((a : ℂ) • D) := by
  intro v L
  have hout : HasDerivAt (fun t ↦ L (X.act (c t) v)) (L (D v)) (a * 0) := by
    simpa using hD v L
  have hinner : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have hcomp := hout.scomp (h := fun t : ℝ ↦ a * t) 0 hinner
  change HasDerivAt (fun t : ℝ ↦ L (X.act (c (a * t)) v)) (L ((a : ℂ) • D v)) 0
  simpa only [Function.comp_def, map_smul, Complex.real_smul, smul_eq_mul] using hcomp

end BMSZ.Theory.Paper.JAMS.Family
