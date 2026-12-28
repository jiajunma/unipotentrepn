import CombUnipotent.Theory.GoodIntegralSchwartzNative

/-! # Subgroup conditions in Cayley and exponential coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

open Cayley NormedSpace

/-- Matrix data giving an exponential chart with a specified tangent
space. Local injectivity suffices for all subsequent constructions. -/
structure Model {G D : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : G →* (D →L[ℝ] D)) (V : Submodule ℝ (D →L[ℝ] D)) : Prop where
  proper : IsProperMap B
  finite : {g | B g = 1}.Finite
  near : ∀ᶠ g in 𝓝 1, Cayley.read (B g) ∈ V
  line : ∀ X ∈ V, ∀ t : ℝ, exp (t • X) ∈ Set.range B

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {B : G →* (D →L[ℝ] D)} {S : Subgroup G} {V : Submodule ℝ (D →L[ℝ] D)}

/-- An affine matrix condition cutting out the subgroup. -/
structure Affine (B : G →* (D →L[ℝ] D)) (S : Subgroup G)
    (P : Submodule ℝ (D →L[ℝ] D)) : Prop where
  member : ∀ g, g ∈ S ↔ B g - 1 ∈ P
  mul : ∀ X ∈ P, ∀ Y ∈ P, X * Y ∈ P

variable {P : Submodule ℝ (D →L[ℝ] D)}

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem Affine.back (h : Affine B S P) {g : G} (hg : g ∈ S) (hu : IsUnit (B g + 1)) :
    Cayley.read (B g) ∈ P := by
  have hx := (h.member g).mp hg
  have ha (Y) (hy : Y ∈ P) : Y * (B g + 1) ∈ P := by
    have he : Y * (B g + 1) = Y * (B g - 1) + Y + Y := by noncomm_ring
    rw [he]
    exact P.add_mem (P.add_mem (h.mul _ hy _ hx) hy) hy
  let L := (LinearMap.mulRight ℝ (B g + 1)).restrict ha
  have hi : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    exact hu.mul_left_inj.mp (congrArg Subtype.val he)
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi ⟨_,hx⟩
  have he : y.val * (B g + 1) = B g - 1 := congrArg Subtype.val hy
  apply P.smul_mem
  unfold Cayley.back
  rw [← he,mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]
  exact y.prop

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem Affine.exp_sub (h : Affine B S P) {X} (hx : X ∈ P) :
    exp X - 1 ∈ P := by
  have := FiniteDimensional.completeSpace ℝ D
  have ht := (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) X)
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,
    one_smul] at ht
  have hp (n : ℕ) : X^(n+1) ∈ P := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ]; exact h.mul _ ih _ hx
  exact P.isClosed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun s ↦ P.sum_mem fun i _ ↦ P.smul_mem _ (hp i))

omit [IsTopologicalGroup G] [T2Space G] in
theorem Model.subgroup (m : Model B V) (p : Affine B S P) :
    Model (B.comp S.subtype) (V ⊓ P) := by
  have hc : IsClosed (S : Set G) := by
    have e : (S : Set G) = (fun g ↦ B g - 1) ⁻¹' (P : Set (D →L[ℝ] D)) :=
      Set.ext (p.member)
    rw [e]
    exact P.isClosed_of_finiteDimensional.preimage (m.proper.continuous.sub continuous_const)
  have ht : Tendsto (S.subtype : S → G) (𝓝 1) (𝓝 1) :=
    continuous_subtypeVal.tendsto (1 : S)
  refine ⟨m.proper.comp hc.isProperMap_subtypeVal,
    m.finite.preimage Subtype.val_injective.injOn,?_,?_⟩
  · have hb : Tendsto B (𝓝 1) (𝓝 1) := by simpa using m.proper.continuous.tendsto 1
    filter_upwards [ht.eventually m.near,(hb.comp ht).eventually near_read] with g hg hh
    exact ⟨hg,p.back g.prop hh.1⟩
  · intro X hx t
    obtain ⟨g,hg⟩ := m.line X hx.1 t
    have h : g ∈ S := (p.member _).mpr (by rw [hg]; exact p.exp_sub (P.smul_mem _ hx.2))
    exact ⟨⟨g,h⟩,hg⟩

end Slice

end BMSZ.Theory.GoodIntegral.Directional
