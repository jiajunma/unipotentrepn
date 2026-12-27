import CombUnipotent.Analysis.IntegralTenPerpendicular

/-! # Howe uniqueness and admissibility give irreducibility of the positive quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

/-- Closed subrepresentations with the original smooth topology. -/
abbrev Invariant (t : G →* (X →L[ℂ] X)) :=
  { S : Submodule ℂ X // IsClosed (S : Set X) ∧ ∀ g x, x ∈ S → t g x ∈ S }

def whole (t : G →* (X →L[ℂ] X)) : Invariant t :=
  ⟨⊤,isClosed_univ,fun _ _ _ ↦ trivial⟩

def ACC (t : G →* (X →L[ℂ] X)) := WellFounded (fun S T : Invariant t ↦ T < S)

/-- A maximal proper subrepresentation of M. -/
def MaximalIn (M S : Invariant t) :=
  S < M ∧ ∀ U : Invariant t, S ≤ U → U < M → U = S

def Howe (t : G →* (X →L[ℂ] X)) : Prop :=
  ∀ S T : Invariant t, MaximalIn (whole t) S → MaximalIn (whole t) T → S = T

theorem maximal_in (h : ACC t) {S M : Invariant t} (hs : S < M) :
    ∃ T : Invariant t, S ≤ T ∧ MaximalIn M T := by
  obtain ⟨T,⟨ht,hm⟩,he⟩ := h.has_min {T | S ≤ T ∧ T < M} ⟨S,le_rfl,hs⟩
  refine ⟨T,ht,hm,fun U hu hu' ↦ ?_⟩
  exact (hu.eq_or_lt.resolve_right (he U ⟨ht.trans hu,hu'⟩)).symm

theorem proper_iff {S : Invariant t} : S < whole t ↔ S.val ≠ ⊤ :=
  show S.val < ⊤ ↔ _ from lt_top_iff_ne_top

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}
variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]

/-- A positive admissible representation of finite length with at most
one maximal proper closed subrepresentation has no proper nonzero one. -/
theorem irreducible (b : UnitaryForm (fun g ↦ t g) B)
    (hf : ACC t) (hu : Howe t)
    (ha : Admissible dk i t) (hw : Accepts dk i t {κ | Continuous κ})
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints) :
    BMSZ.Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap) := by
  intro S hc he
  by_cases h : S = ⊤
  · exact Or.inr h
  let R : Invariant t := ⟨S,hc,he⟩
  obtain ⟨M,hM,hm⟩ := maximal_in hf (S := R) (proper_iff.mpr h)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_lt (show M.val < ⊤ from hm.1)
  obtain ⟨y,hy,hxy⟩ := separates b M.val M.prop.1 M.prop.2 ha hw hs hsep hx
  let T : Invariant t := ⟨perpendicular B M.val,closed_perpendicular b M.val,
    stable_perpendicular b M.val M.prop.2⟩
  have ht : T.val = ⊤ := by
    by_contra hn
    obtain ⟨N,hN,hn'⟩ := maximal_in hf (S := T) (proper_iff.mpr hn)
    have hnm := hu N M hn' hm
    subst N
    have hz := disjoint_perpendicular b M.val (hN hy) hy
    simp [hz] at hxy
  left
  rw [Submodule.eq_bot_iff]
  intro z hz
  exact disjoint_perpendicular b M.val (hM hz) (show z ∈ T.val from ht.symm ▸ Submodule.mem_top)

end InductionStep

end BMSZ.Analysis.SectionTen
