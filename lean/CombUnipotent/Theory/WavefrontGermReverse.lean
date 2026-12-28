import CombUnipotent.Theory.WavefrontGermPushforward

/-! # Left Haar measure in the inverse of the compact times parabolic coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {P : Subgroup G} {i : K →* G}
    (hp : IsClosed (P : Set G)) (hi : Continuous i)
    (h : ∀ g : G, ∃ p : P, ∃ k : K, g = p.val * i k)
    (dp : Measure P) [dp.IsHaarMeasure]
    (dk : Measure K) [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
    [dk.IsOpenPosMeasure] [IsFiniteMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include hp hi h dg in
theorem reverse_haar :
    ((dp.prod dk).map (fun z ↦ (Iwasawa.factor P i z)⁻¹)).IsHaarMeasure := by
  let : LocallyCompactSpace P := hp.locallyCompactSpace
  let : SecondCountableTopology P :=
    inferInstanceAs (SecondCountableTopology (P : Set G))
  obtain ⟨δ,R,hm⟩ := haar_flag hp hi h dp
  let T (z : P × K) := (Iwasawa.factor P i z)⁻¹
  have ht : IsProperMap T := (Homeomorph.inv G).isProperMap.comp (proper_factor hp hi)
  have mt := ht.continuous.measurable
  apply map_haar ht ((Homeomorph.inv G).surjective.comp (Iwasawa.factor_onto h))
  constructor
  intro g
  apply Measure.ext_of_lintegral
  intro f hf
  have hf' : Measurable (fun x : G ↦ f (g*x)) := hf.comp (measurable_const_mul g)
  have hF : Measurable (fun x : G ↦ f x⁻¹) := hf.comp measurable_inv
  have he := Iwasawa.right R hm dk dg g⁻¹ hF
  rw [lintegral_map hf (measurable_const_mul g),lintegral_map hf' mt,lintegral_map hf mt,
    lintegral_prod_symm (fun z ↦ f (g*T z)) (hf'.comp mt).aemeasurable,
    lintegral_prod_symm (fun z ↦ f (T z)) (hf.comp mt).aemeasurable]
  simpa only [T,Iwasawa.factor,mul_inv_rev,inv_inv] using he

end BMSZ.Theory.WavefrontRow.Incidence.Germs
