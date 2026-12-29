import CombUnipotent.Analysis.IntegralTenCstar

/-! # Equality across a quotient by the smaller full lifts -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen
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
  {A : WeakAC.{u} D}

universe v₁ v₂ v₃ v₄
open Symplectic Heisenberg

variable {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : D → X →L[ℂ] X} [SecondCountableTopology K] [TopologicalSpace D]
  {H : J → Type*} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] {l m : J → ℕ}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B : ∀ j, Oscillator (H j × G) (l j)} {C : ∀ j, Oscillator (D × H j) (m j)}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : G →* (E →L[ℂ] E)}
  {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] {r : D → Y →L[ℂ] Y}


include dk in
/-- An exact sequence with smaller full lifts on the right compares
arbitrary weak readings on the left and middle terms. -/
theorem smaller_quotient {a b : SYD.Cycle}
    (h : Setup s xs q) (hC : s = .Cstar) (hi : Continuous i)
    (hv : A.Visible P i (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ j, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i xs.sum (full (C j) (full (B j) π)))
    (hx : A.has t a) (hy : A.has r b)
    (hen : ThirdQuotient t r (piAct (fun j ↦ ⇑(full (C j) (full (B j) π))))) :
    a = b := by
  have hc : Continuous fun k ↦ (i k)⁻¹ := by
    simpa only [Function.comp_def,map_inv] using hi.comp continuous_inv
  exact WeakAC.exact (dk := dk) h hC hv hl
    (fun j ↦ Two.smaller_strong π (B j) (C j) hc)
    (fun j ↦ Two.smaller_accepts π (B j) (C j) hc)
    (fun j ↦ Two.smaller_dual π (B j) (C j))
    hx hy hen

end BMSZ.Theory.LeviExtension
