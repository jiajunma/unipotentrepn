import CombUnipotent.Analysis.IntegralTenTest

/-! # Simultaneous comparison on the actual family in (10.2) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u

variable {K L G D : Type*} [Group K] [Group L] [Group G] [Group D]
  [TopologicalSpace K] [TopologicalSpace D] [MeasurableSpace K] [MeasurableSpace G]
  {dk : Measure K} {dg : Measure G}
  {i : K →* L} {j : G →* L} {ι : D →* L}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {F : Type*} [AddCommGroup F] [Module ℂ F] {α : G → Pairing E F}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {U : Cases s xs → Type}
  [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, TopologicalSpace (U k)]
  {σ : ∀ k, L → U k →L[ℂ] U k} {a b : Signs × Bool → Three} {A : WeakAC.{u} D}

abbrev Tests (dg : Measure G) (dk : Measure K) (i : K →* L) (j : G →* L) (ι : D →* L)
    (A : WeakAC.{u} D) (α : G → Pairing E F) (σ : ∀ k, L → U k →L[ℂ] U k)
    (q : Signs) (v : MarkedCycle) (a b : Signs × Bool → Three) :=
  ∀ k : Cases s xs, Tested dg dk i j ι A α (σ k) (a k.val) (b k.val)
    (formula s xs q k.val.1 (source v k.val.2)) (secondMap s xs q k.val.1 (a k.val).integral)

def Equalities (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle)
    (a b : Signs × Bool → Three) : Prop :=
  ∀ k ∈ tests s xs.sum,
    (a k).agree (formula s xs q k.1 (source v k.2)) ∧
    (b k).agree (secondMap s xs q k.1 (a k).integral)

variable (T : Tests dg dk i j ι A α σ q v a b)

include T in
theorem Tests.conclude (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (ht : Total s xs q v b) : Equalities s xs q v a b := by
  have hc (k) (hk : k ∈ tests s xs.sum) :
      Bounds s xs q k.1 (source v k.2) (a k).integral (b k).integral :=
    ⟨(T ⟨k,hk⟩).upper.1.effective, (T ⟨k,hk⟩).upper.1.le,(T ⟨k,hk⟩).upper.2.le⟩
  intro k hk
  obtain ⟨e₁,e₂⟩ := equality h.good h.part h.size h.row h.star_even hv
    (fun k ↦ (a k).integral) (fun k ↦ (b k).integral) hc ht k hk
  exact ⟨Comparison.exact (T ⟨k,hk⟩).upper.1 e₁,Comparison.exact (T ⟨k,hk⟩).upper.2 e₂⟩

end BMSZ.Analysis.SectionTen
