import CombUnipotent.Analysis.IntegralTenSmaller

/-! # Additivity at the exact sequence of Theorem 7.12(d) -/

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
  {J : Type} [Fintype J] {Z : J → Type u}
  [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)] [∀ j, TopologicalSpace (Z j)]
  [∀ j, IsTopologicalAddGroup (Z j)] {σ : ∀ j, D → Z j →L[ℂ] Z j}
  {A : WeakAC.{u} D}

universe v₁ v₂ v₃ v₄


theorem WeakAC.exact (h : Setup s xs q) (hC : s = .Cstar)
    (hv : A.Visible P i (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ j, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i xs.sum (σ j))
    (hs : ∀ j x, Continuous fun k ↦ σ j (i k)⁻¹ x)
    (ha : ∀ j, Accepts dk (fun k ↦ (i k)⁻¹) (σ j) {κ | Continuous κ})
    (hd : ∀ j, SeparatingDual ℂ (Z j))
    {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [PolynormableSpace ℂ Y] {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}
    {a b : SYD.Cycle} (hx : A.has t a) (hy : A.has r b)
    (hen : ThirdQuotient t r (piAct σ)) : a = b := by
  obtain ⟨d,h',hi,_,_,_,_,L,hL,_,he⟩ := hen
  have hJ := A.quotient hx hy d hi h'
  have : SeparatingDual ℂ (Cokernel d) := separating_quotient (S := d.range) hi.isClosed_range
  exact (sub_eq_zero.mp (WeakAC.boundary h hC hv hl hs ha hd hJ hL he)).symm

end BMSZ.Analysis.SectionTen
