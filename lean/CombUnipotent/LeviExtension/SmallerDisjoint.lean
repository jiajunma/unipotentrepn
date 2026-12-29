import CombUnipotent.Analysis.IntegralTenSmaller
import CombUnipotent.Analysis.IntegralCycleFamilyWeakVisible

/-! # The smaller quotient misses each open point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

variable {D V K O : Type} [Group D] [AddCommGroup V] [Module ℂ V] [Group K] [Fintype O]
  {P : Paths V D O} {i : K →* D}

variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  [FiniteDimensional ℂ V]
  {s : Kind} {xs : DualPart} {q : Signs}
  {J : Type} [Fintype J] {Z : J → Type}
  [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)] [∀ j, TopologicalSpace (Z j)]
  [∀ j, IsTopologicalAddGroup (Z j)] {σ : ∀ j, D → Z j →L[ℂ] Z j}

universe v₁ v₂ v₃ v₄


/-- A quotient of the smaller lifts omits every open point for
every good filtration, without a global orbit hypothesis. -/
theorem smaller_disjoint (h : Setup s xs q) (hC : s = .Cstar)
    (hl : ∀ j, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i xs.sum (σ j))
    (hs : ∀ j x, Continuous fun k ↦ σ j (i k)⁻¹ x)
    (ha : ∀ j, Accepts dk (fun k ↦ (i k)⁻¹) (σ j) {κ | Continuous κ})
    (hd : ∀ j, SeparatingDual ℂ (Z j))
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [SeparatingDual ℂ Y] {r : D → Y →L[ℂ] Y} {M : Layers V Y}
    (hM : Layers.Good P i r M) {p : (∀ j, Z j) →L[ℂ] Y}
    (hp : Function.Surjective p) (he : ∀ g x, p (piAct σ g x) = r g (p x))
    {x : Module.End ℂ V} (hx : HasColumns x (doubledOrbit s xs (q.1+q.2))) :
    Moment.point x ∉ Module.support (Poly V) M.Gr := by
  choose F hF h0 using fun j ↦ (hl j).grade
  have hsum := Layers.Good.sum hF
  have := separating_sum hd
  obtain ⟨G,hG,T,hT⟩ := hsum.image (strong_sum hs) (accepts_sum hs ha) p hp he
  intro hx'
  have hmem := Weak.support_le hM hG hx'
  have hb := ((Layers.product_cutOff F h0).quotient T hT).rank hmem
  rw [doubled_rank h.good (by rw [hC]; rfl) h.part hx] at hb
  have := h.size
  omega

end BMSZ.Theory.LeviExtension
