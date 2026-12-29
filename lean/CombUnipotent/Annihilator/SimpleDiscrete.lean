import CombUnipotent.Annihilator.OrdinaryProfile
import CombUnipotent.Annihilator.ClassProfile
import CombUnipotent.Annihilator.FirstFactor
import CombUnipotent.Annihilator.AllWeights
import CombUnipotent.Annihilator.GeneralSeries

/-! # Finite multiplicities for all simple highest weight modules -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


theorem Flag.finite_factor {M : Fibre D.U} {V : Submodule ℂ M.V}
    {ι : Type} {b : Basis ι ℂ M.V} {ω : ι → B.Weight}
    (h : B.EigenBasis (M := M) b ω) (μ : B.Weight)
    (fd : FiniteDimensional ℂ (B.spaceAt M μ))
    {l : List I} {A : I → Fibre D.U} (s : Series M A V l)
    {i : I} (hi : i ∈ l) : FiniteDimensional ℂ (B.spaceAt (A i) μ) := by
  induction s with
  | nil => simp at hi
  | @add U V l j s le f ih =>
    rw [List.mem_append,List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact ih hi
    have := Submodule.finiteDimensional_of_le (show V ⊓ B.spaceAt M μ ≤ B.spaceAt M μ from inf_le_right)
    rw [← Flag.layer_range h μ f]
    infer_instance

namespace Standards
variable (Z : Standards R Y)

theorem head_occurs (ν : B.Weight) : Z.label ν ∈ Z.factors ν := by
  obtain ⟨l,h,_⟩ := Z.first_factor R.lowered R.positive_cartan Z.label_surjective ν
  exact h.mem_iff.mpr List.mem_cons_self

include Z in
theorem simple_discrete (i : I) : B.DiscreteWeights (Y.obj i) := by
  obtain ⟨ν,rfl⟩ := Z.label_surjective i
  obtain ⟨v,_,hv,hc⟩ := (Z.quotient ν).2
  obtain ⟨ι,b,p,hb,_⟩ := R.weight_basis R.lowered (ν := ν) (M := Y.obj (Z.label ν))
    (v := v) ⟨hv,hc⟩
  refine ⟨⟨ι,b,_,hb⟩,fun μ ↦ ?_⟩
  have hm := (R.ordinary_profile (Z.kernel ν) (Z.cyclic ν) (μ + R.rho)).1
  rw [add_sub_cancel_right] at hm
  obtain ⟨e,he⟩ := R.of_words (Z.kernel ν).ge
    (R.verma_pbw ν (Z.obj ν) (Z.generator ν) (Z.kernel ν) (Z.cyclic ν))
  exact Flag.finite_factor he μ hm (Z.series ν) (Z.head_occurs ν)


end Standards
end BMSZ.Counting.Continuation.AV
