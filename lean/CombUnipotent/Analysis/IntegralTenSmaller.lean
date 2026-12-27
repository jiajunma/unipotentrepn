import CombUnipotent.Analysis.IntegralTenWeak
import CombUnipotent.Analysis.IntegralGradedAverages

/-! # The smaller terms in the proof of Lemma 10.6 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
variable {D V K O : Type*} [Group D] [AddCommGroup V] [Module ℂ V] [Group K] [Fintype O]
  {P : Paths V D O} {i : K →* D}

/-- The graded surjection of Lemma 8.4 for the last full lift. The
previous factor and the two moment maps can vary with the signature.
Only the dimension of the intermediate space is fixed. -/
inductive Smaller (P : Paths V D O) (i : K →* D) (k : ℕ) {X : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] (t : D → X →L[ℂ] X) : Prop where
  | mk (F : Layers V X) (h : Layers.Good P i t F)
      {W Φ C U : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup C] [Module ℂ C] [Module (Poly V) C] [AddCommGroup U] [Module ℂ U]
      (hw : Module.finrank ℂ W + 2 = k)
      {a : Φ → V →ₗ[ℂ] W} {b : Φ → W →ₗ[ℂ] V}
      {e : C →ₗ[ℂ] (Φ → ℂ)} {p : TensorProduct ℂ C U →ₗ[ℂ] F.Gr}
      (g : Moment.Graded a b e p) : Smaller P i k t

theorem Smaller.grade {k : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : D → X →L[ℂ] X} (h : Smaller P i k t) :
    ∃ F : Layers V X, Layers.Good P i t F ∧ CutOff V (k-2) F.Gr := by
  cases h with
  | mk F h hw g => exact ⟨F,h,g.cutOff (by omega)⟩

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

theorem WeakAC.boundary (h : Setup s xs q) (hC : s = .Cstar)
    (hv : A.Visible P i (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ j, Smaller.{_,_,_,_,_,v₁,v₂,v₃,v₄} P i xs.sum (σ j))
    (hs : ∀ j x, Continuous fun k ↦ σ j (i k)⁻¹ x)
    (ha : ∀ j, Accepts dk (fun k ↦ (i k)⁻¹) (σ j) {κ | Continuous κ})
    (hd : ∀ j, SeparatingDual ℂ (Z j))
    {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [SeparatingDual ℂ Y] {r : D → Y →L[ℂ] Y} {c : SYD.Cycle}
    (hy : A.has r c) {p : (∀ j, Z j) →L[ℂ] Y}
    (hp : Function.Surjective p) (he : ∀ g x, p (piAct σ g x) = r g (p x)) :
    c = 0 := by
  choose F hF h0 using fun j ↦ (hl j).grade
  have hsum := Layers.Good.sum hF
  have := separating_sum hd
  obtain ⟨G,hG,T,hT⟩ := hsum.image (strong_sum hs) (accepts_sum hs ha) p hp he
  by_contra hc
  obtain ⟨x,hx,hmem⟩ := hv hy G hG hc
  have hb := ((Layers.product_cutOff F h0).quotient T hT).rank hmem
  rw [doubled_rank h.good (by rw [hC]; rfl) h.part hx] at hb
  have := h.size
  omega

end BMSZ.Analysis.SectionTen
