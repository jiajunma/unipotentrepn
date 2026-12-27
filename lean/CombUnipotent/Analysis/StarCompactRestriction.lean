import CombUnipotent.Analysis.StarCompactSource

/-! # Deriving compact admissibility from the ambient injection -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {K H : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K → H}
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V}
  {τ : H → W →L[ℂ] W} {ρ : H → Z →L[ℂ] Z}

/-- Both actions admit compact averages. No multiplicity condition
on this summand is assumed. -/
structure CompactAverages (dk : Measure K) (i : K → H)
    (π : H → U →L[ℂ] U) (σ : H → V →L[ℂ] V) (B : Pairing U V) : Prop
    extends CompactPair dk i π σ B where
  inverse : ∀ x, Continuous fun k ↦ π (i k)⁻¹ x
  accept : Accepts dk (fun k ↦ (i k)⁻¹) π {κ | Continuous κ}

/-- The preimage of the finite range under an injection is finite
dimensional. Its vectors represent the compact averages in the source. -/
theorem CompactAverages.of_injection (b : CompactAverages dk i π σ B)
    (c : CompactSource dk i τ ρ C) (hf : Function.Injective f)
    (he : ∀ h x, f (π h x) = τ h (f x)) : CompactSource dk i π σ B := by
  refine ⟨b.toCompactPair,?_,b.inverse⟩
  intro κ hκ hfin
  obtain ⟨S,hS,hs⟩ := c.finite _ hκ hfin
  let T := S.comap f.toLinearMap
  let l : T →ₗ[ℂ] S := (f.toLinearMap.comp T.subtype).codRestrict S (fun x ↦ x.prop)
  have hl : Function.Injective l := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  refine ⟨T,FiniteDimensional.of_injective l hl,fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := b.accept _ hκ x
  obtain ⟨z,hz,he'⟩ := hs (f x)
  refine ⟨y,?_,hy⟩
  have hh : f y = z := by
    apply sub_eq_zero.mp
    apply c.paired.left
    intro v
    let L : W →L[ℂ] ℂ := ⟨C.flip v,c.paired.continuous.comp (continuous_id.prodMk continuous_const)⟩
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    change (L.comp f) y = L z
    rw [hy,he']
    simp only [ContinuousLinearMap.comp_apply,he]
  change f y ∈ S
  rwa [hh]

section
variable {J : Type*} [Fintype J] {U V : J → Type*}
  [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] [∀ j, TopologicalSpace (U j)]
  [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, TopologicalSpace (V j)]
  {B : ∀ j, Pairing (U j) (V j)}
  {π : ∀ j, H → U j →L[ℂ] U j} {σ : ∀ j, H → V j →L[ℂ] V j}
  [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasure dk]
open IntegralTests

theorem CompactAverages.sum (b : ∀ j, CompactAverages dk i (π j) (σ j) (B j)) :
    CompactAverages dk i (piAct π) (piAct σ) (sumPair B) where
  toCompactPair := CompactPair.sum fun j ↦ (b j).toCompactPair
  inverse x := continuous_pi fun j ↦ (b j).inverse (x j)
  accept := accepts_sum (fun j ↦ (b j).inverse) fun j ↦ (b j).accept

end
end BMSZ.Analysis.StarExact
