import CombUnipotent.Theory.GoodIntegralPlaneWords

/-! # A local parabolic-compact chart from the two tangent spaces -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Filter Topology
open scoped Classical

namespace Directional

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T1Space K] [CompactSpace K]

theorem product_frame (T : G →* (E →L[ℝ] E)) (P : Subgroup G) (i : K →* G)
    (V A B : Submodule ℝ (E →L[ℝ] E)) (hs : V = A ⊔ B)
    (hT : IsProperMap T) (hk : {g | T g = 1}.Finite) (hp : IsClosed (P : Set G))
    (hi : Continuous i) (hj : Function.Injective i)
    (he : ∀ X ∈ A, ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range (T.comp P.subtype))
    (hf : ∀ X ∈ B, ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range (T.comp i))
    (hr : ∀ᶠ g in 𝓝 (1:G), Cayley.read (T g) ∈ V) : Nonempty (Multiplication P i) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨p,k,hsum⟩ := sum_sections hs
  have hP : IsProperMap (T.comp P.subtype) := hT.comp hp.isProperMap_subtypeVal
  have hK : IsProperMap (T.comp i) := (hT.continuous.comp hi).isProperMap
  have hp' : {z | (T.comp P.subtype) z = 1}.Finite :=
    hk.preimage (show Function.Injective P.subtype from Subtype.val_injective).injOn
  have hk' : {z | (T.comp i) z = 1}.Finite := hk.preimage hj.injOn
  obtain ⟨u,hu,hdu⟩ := word_comp _ A hP hp' he p
  obtain ⟨v,hv,hdv⟩ := word_comp _ B hK hk' hf k
  let w := fun z ↦ (u z).val * i (v z)
  have hd : HasStrictFDerivAt (T ∘ w) V.subtypeL 0 := by
    have heq : T ∘ w = (T.comp P.subtype ∘ u) * (T.comp i ∘ v) :=
      funext fun _ ↦ map_mul _ _ _
    rw [heq]
    have hu₀ : (T.comp P.subtype ∘ u) 0 = 1 := by
      rw [Function.comp_apply,hu.zero,map_one]
    have hv₀ : (T.comp i ∘ v) 0 = 1 := by rw [Function.comp_apply,hv.zero,map_one]
    exact (Diagonal.Forms.clm_product _ _ _ _ hdu hdv hu₀ hv₀).congr_fderiv hsum
  obtain ⟨c⟩ := Cayley.frame V T w hT.continuous (Cayley.local_inj hk) hr hd
  exact ⟨{ V := V
           B := E →L[ℝ] E
           T := T
           cont := hT.continuous
           p := u
           k := v
           parabolic := hu
           compact := hv
           frame := c }⟩

end Directional

end BMSZ.Theory.GoodIntegral
