import CombUnipotent.Theory.SiegelOrthogonalTest

/-! # Stable orthogonal complements for continuous functions -/

noncomputable section

namespace BMSZ.Theory.SiegelOrthogonal
open scoped Classical ComplexConjugate
open Module MeasureTheory SiegelRegular

variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {U V W : Submodule ℂ (G → ℂ)} {f g h : G → ℂ}
  (μ : Measure G) [IsFiniteMeasure μ]

def orthogonal (h : Regular V) (hu : U ≤ V) : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ V ∧ ∀ g ∈ U, pair μ g f = 0}
  zero_mem' := ⟨V.zero_mem,fun g _ ↦ by simp [pair]⟩
  add_mem' {f g} hf hg := by
    refine ⟨V.add_mem hf.1 hg.1,fun z hz ↦ ?_⟩
    rw [add μ (h _ (hu hz)) (h _ hf.1) (h _ hg.1),hf.2 z hz,hg.2 z hz,zero_add]
  smul_mem' c f hf := ⟨V.smul_mem c hf.1,
    fun z hz ↦ by rw [smul μ c z f,hf.2 z hz,mul_zero]⟩

theorem complement [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [FiniteDimensional ℂ V] (h : Regular V) (hu : U < V)
    (hv : Stable V) (hs : Stable U) :
    ∃ W ≤ V, Stable W ∧ W ≠ ⊥ ∧ Disjoint U W := by
  let W := orthogonal μ h hu.le
  refine ⟨W,fun _ hf ↦ hf.1,?_,?_,?_⟩
  · intro k f hf
    refine ⟨hv k f hf.1,fun g hg ↦ ?_⟩
    rw [translate]
    exact hf.2 _ (hs _ _ hg)
  · obtain ⟨f,hf,hn,he⟩ := witness μ h hu
    exact W.ne_bot_iff.mpr ⟨f,⟨hf,he⟩,hn⟩
  apply Submodule.disjoint_def.mpr
  intro f hf hW
  by_contra hn
  exact positive μ (h _ hW.1) hn (hW.2 f hf)

omit [MeasurableSpace G] [BorelSpace G] in
theorem split [Group G] [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℂ V]
    (h : Regular V) (hu : U < V) (hv : Stable V) (hs : Stable U) :
    ∃ W ≤ V, Stable W ∧ W ≠ ⊥ ∧ Disjoint U W := by
  let _ := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  exact complement Measure.haar h hu hv hs

end BMSZ.Theory.SiegelOrthogonal
