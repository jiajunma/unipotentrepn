import CombUnipotent.Theory.FineSectionsSmooth
import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Analysis.StarGenerationAlgebraic
import CombUnipotent.LeviExtension.CompactModelOverlap

/-! # Continuous right finite functions with vector coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open FineExterior Analysis.OpenCell.Compact
open Analysis.StarExact.Decay

section Functions
variable {L V W : Type} [Group L] [TopologicalSpace L]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]

/-- Vector coefficients of compact representations, using simultaneous
right translates. The scalar version is `FineExterior.RightFinite`. -/
def compactCoefficients (L V : Type) [Group L] [TopologicalSpace L]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] : Submodule ℂ (L → V) where
  carrier := {f | Continuous f ∧ ∃ P : Submodule ℂ (L → V), Module.Finite ℂ P ∧
    ∀ k, (fun l ↦ f (l*k)) ∈ P}
  zero_mem' := ⟨continuous_const,⊥,inferInstance,fun _ ↦ Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨cf,U,fu,hu⟩ ⟨cg,W,fw,hw⟩
    exact ⟨cf.add cg,U ⊔ W,inferInstance,fun k ↦
      Submodule.mem_sup.mpr ⟨_,hu k,_,hw k,rfl⟩⟩
  smul_mem' := by
    rintro c f ⟨cf,U,fu,hu⟩
    exact ⟨continuous_const.smul cf,U,fu,fun k ↦ U.smul_mem c (hu k)⟩

theorem compactCoefficients_scalar {f : L → ℂ} :
    f ∈ compactCoefficients L ℂ ↔ Continuous f ∧ RightFinite f := Iff.rfl

theorem compactCoefficients_map {f : L → V} (hf : f ∈ compactCoefficients L V)
    (p : V →L[ℂ] W) : p ∘ f ∈ compactCoefficients L W := by
  obtain ⟨cf,U,fu,hu⟩ := hf
  let g : (L → V) →ₗ[ℂ] (L → W) :=
    LinearMap.pi fun k ↦ p.toLinearMap.comp (LinearMap.proj k)
  exact ⟨p.continuous.comp cf,U.map g,Module.Finite.map _ _,fun k ↦ ⟨_,hu k,rfl⟩⟩

theorem compactCoefficients_smooth [IsTopologicalGroup L] [CompactSpace L]
    {A : Set (ℝ → L)} (h : ∀ d ∈ A, Direction d)
    {f : L → V} (hf : f ∈ compactCoefficients L V) : Smooth A f := by
  intro p n
  obtain ⟨c,r⟩ := compactCoefficients_scalar.mp (compactCoefficients_map hf p)
  exact FineSections.smooth (f := ⟨p ∘ f,c⟩) r h n

theorem compactCoefficients_value {f : L → V} (hf : f ∈ compactCoefficients L V) :
    ∃ P : Submodule ℂ V, Module.Finite ℂ P ∧ ∀ k, f k ∈ P := by
  obtain ⟨_,U,fu,hu⟩ := hf
  refine ⟨U.map (LinearMap.proj 1),Module.Finite.map _ _,fun k ↦ ⟨_,hu k,?_⟩⟩
  change f (1*k) = f k
  rw [one_mul]

end Functions

/-- The compact picture on the actual overlap. -/
def compactModule (S : Sections D X Y) : Submodule ℂ (K → X.V) where
  carrier := {f | f ∈ compactCoefficients K X.V ∧ CompactLaw S f}
  zero_mem' := ⟨Submodule.zero_mem _,by intro p k e l; simp⟩
  add_mem' := by
    rintro f g ⟨a,b⟩ ⟨c,d⟩
    refine ⟨Submodule.add_mem _ a c,?_⟩
    intro p k e l
    simp only [Pi.add_apply,b p k e,d p k e,map_add]
  smul_mem' := by
    rintro c f ⟨a,b⟩
    refine ⟨Submodule.smul_mem _ c a,?_⟩
    intro p k e l
    simp only [Pi.smul_apply,b p k e,map_smul]

end BMSZ.Theory.LeviExtension
