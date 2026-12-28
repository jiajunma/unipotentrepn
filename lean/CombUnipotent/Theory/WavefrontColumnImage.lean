import CombUnipotent.Theory.WavefrontColumnProbe
import CombUnipotent.Theory.WavefrontColumnAdmissible

/-! # Reconstruction of a finite-dimensional column from point evaluations -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {P K : Subgroup G} {dp : Measure P}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [T2Space E]
    {W : P →* (E →L[ℂ] E)} {f : G → ℂ}
    {ρ : Action G} (e : G → ρ.V →L[ℂ] E)
    (hr : ∀ h g y, e g (ρ.act h y) = e (g*h) y)
    (he : ∀ y z, (∀ g, e g y = e g z) → y = z)
    {T : K → E → ρ.V}
    (r : ∀ t x h, Frechet.Represents dp (vector W f t.val x h) (e h (T t x)))
variable [IsTopologicalGroup G] [BorelSpace G] [dp.IsHaarMeasure]
    [FirstCountableTopology E] [CompleteSpace E] [SeparatingDual ℂ E]
    (hp : IsClosed (P : Set G))
    (hw : ∀ x, Continuous (fun p ↦ W p x))
    (hf : Continuous f) (hs : HasCompactSupport f)

include he r hp hw hf hs in
omit [T2Space E] in
theorem reconstruction (Z : Submodule ℂ ρ.V) [FiniteDimensional ℂ Z]
    (hz : ∀ t x, T t x ∈ Z) :
    ∃ (J : Type) (_ : Fintype J) (v : J → ρ.V) (d : K → J → E →L[ℂ] ℂ),
      ∀ t x, T t x = ∑ j, d t j x • v j := by
  let I := G × (E →L[ℂ] ℂ)
  let L (i : I) := (i.2.comp (e i.1)).toLinearMap
  have hL : ∀ y, (∀ i, L i y = 0) → y = 0 := by
    intro y hy
    apply he
    intro g
    rw [map_zero]
    by_contra hne
    obtain ⟨l,hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hne
    exact hl (hy (g,l))
  obtain ⟨J,j,s,v,_,ev⟩ := interpolate L hL Z
  choose d hd using fun (t : K) (i : J) ↦ probe_fixed hp hw hf hs dp (s i).1 t.val (s i).2
  refine ⟨J,j,v,d,fun t x ↦ (ev _ (hz t x)).trans ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • v i) (hd t i x _ (r t x (s i).1)).symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
