import CombUnipotent.Annihilator.WeightBasis

/-! # Finiteness and character formulas for a diagonalizable extension -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {X M N : Fibre D.U}

theorem finite_extension {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (q : E →ₗ[ℂ] F) (hk : FiniteDimensional ℂ q.ker)
    (hr : FiniteDimensional ℂ q.range) : FiniteDimensional ℂ E := by
  have := Module.Finite.of_surjective q.quotKerEquivRange.symm.toLinearMap
    q.quotKerEquivRange.symm.surjective
  exact Module.Finite.of_submodule_quotient q.ker

theorem WeightBasis.series_finite {I : Type} {A : I → Fibre D.U}
    (h : B.WeightBasis M) (hd : ∀ i, B.DiscreteWeights (A i))
    {V : Submodule ℂ M.V} {l : List I} (s : Series M A V l) (μ : B.Weight) :
    FiniteDimensional ℂ (V ⊓ B.spaceAt M μ : Submodule ℂ M.V) := by
  obtain ⟨ι,b,ω,hb⟩ := h
  induction s with
  | nil => rw [bot_inf_eq]; infer_instance
  | @add U V l i s le f ih =>
    apply finite_extension (layer μ f)
    · exact Module.Finite.of_surjective (layer_kernel μ le f).symm.toLinearMap
        (layer_kernel μ le f).symm.surjective
    rw [layer_range hb]
    exact (hd i).2 μ

theorem WeightBasis.of_series {I : Type} {A : I → Fibre D.U}
    (h : B.WeightBasis M) (hd : ∀ i, B.DiscreteWeights (A i))
    {l : List I} (s : Series M A ⊤ l) : B.DiscreteWeights M := by
  refine ⟨h,fun μ ↦ ?_⟩
  have he := h.series_finite hd s μ
  rwa [top_inf_eq] at he

end BMSZ.Counting.Continuation.AV.Flag

namespace BMSZ.Counting.Continuation.AV
open Module Wall

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

theorem Standards.standard_discrete (Z : Standards R Y) (ν : B.Weight) :
    B.DiscreteWeights (Z.obj ν) := by
  obtain ⟨b,hb⟩ := R.of_words (Z.kernel ν).ge
    (R.verma_pbw ν (Z.obj ν) (Z.generator ν) (Z.kernel ν) (Z.cyclic ν))
  exact Flag.WeightBasis.of_series ⟨_,b,_,hb⟩ Z.simple_discrete (Z.series ν)

theorem Flag.Roots.series_character (R : B.Roots) {M : Fibre D.U}
    (h : B.DiscreteWeights M) {l : List I} (s : Series M Y.obj ⊤ l) :
    R.character Y (classOf l) = R.profile M := by
  obtain ⟨⟨ι,b,ω,hb⟩,hd⟩ := h
  funext μ
  rw [R.character_class,Flag.series_dimension hb _ (hd _) s,top_inf_eq]
  rfl

end BMSZ.Counting.Continuation.AV
