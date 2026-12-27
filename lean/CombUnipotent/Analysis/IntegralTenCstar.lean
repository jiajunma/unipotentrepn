import CombUnipotent.Analysis.IntegralTenTotal
import CombUnipotent.Analysis.SymplecticFullAverages

/-! # Reading off the weak equality in Lemma 10.6 for the actual full lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
variable {D V K O : Type*} [Group D] [AddCommGroup V] [Module ℂ V] [Group K] [Fintype O]
  {P : Paths V D O} {i : K →* D}
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  [FiniteDimensional ℂ V]
  {s : Kind} {xs : DualPart} {q : Signs}
  {J : Type} [Fintype J]
  {A : WeakAC.{u} D} {b : Signs × Bool → Three} {v : MarkedCycle}

universe v₁ v₂ v₃ v₄
open Symplectic Heisenberg

variable {X : Cases s xs → Type u}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
  {t : ∀ j, D → X j →L[ℂ] X j}
  [SecondCountableTopology K] [TopologicalSpace D]
  {H : J → Type*} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] {l m : J → ℕ}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B : ∀ j, Oscillator (H j × G) (l j)} {C : ∀ j, Oscillator (D × H j) (m j)}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : G →* (E →L[ℂ] E)}
  {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] {r : D → Y →L[ℂ] Y}

include dk in
theorem WeakAC.lemma_10_6_d
    (h : Setup s xs q) (hC : s = .Cstar) (hi : Continuous i)
    (hv : A.Visible P i (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ j, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i xs.sum (full (C j) (full (B j) π)))
    (hx : ∀ j, A.has (t j) (forget (b j.val).integral))
    (hy : A.has r (InducedWeak s xs q v))
    (hen : ThirdQuotient (piAct t) r (piAct (fun j ↦ ⇑(full (C j) (full (B j) π))))) :
    Total s xs q v b := by
  have hc : Continuous fun k ↦ (i k)⁻¹ := by
    simpa only [Function.comp_def,map_inv] using hi.comp continuous_inv
  have he := WeakAC.exact (dk := dk) h hC hv hl
    (fun j ↦ Two.smaller_strong π (B j) (C j) hc)
    (fun j ↦ Two.smaller_accepts π (B j) (C j) hc)
    (fun j ↦ Two.smaller_dual π (B j) (C j))
    (WeakAC.test_sum hx) hy hen
  have hh : doubleFactor s = 1 := by rw [hC]; rfl
  unfold Total
  rw [hh,one_smul]
  exact he

end BMSZ.Analysis.SectionTen
