import CombUnipotent.Analysis.SphericalRootsCoveredPositive

/-! # Finite covers inherit second countability -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

namespace Cover

variable (L : Cover G H) [T2Space G]

omit [IsTopologicalGroup H] in
theorem neighborhood (h : (L.proj.ker : Set G).Finite) (g : G) :
    ∃ U : Set G, g ∈ U ∧ IsOpen U ∧ Set.InjOn L.proj U := by
  let S := (L.proj.ker : Set G) \ {1}
  have hS : IsOpen Sᶜ := (h.sdiff (t := {1})).isClosed.isOpen_compl
  let f (p : G × G) := p.1 * p.2⁻¹
  have hf : Continuous f := continuous_fst.mul continuous_snd.inv
  obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp
    ((hS.preimage hf).mem_nhds (show (g,g) ∈ _ from by simp [f,S]))
  obtain ⟨W,hw,ho,hg⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  refine ⟨W,hg,ho,fun x hx y hy hxy ↦ ?_⟩
  have h' : x * y⁻¹ ∉ S := he (show (x,y) ∈ U ×ˢ V from ⟨(hw hx).1,(hw hy).2⟩)
  by_contra hn
  exact h' ⟨MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hxy,mul_inv_cancel]),
    fun hh ↦ hn (mul_inv_eq_one.mp hh)⟩

omit [IsTopologicalGroup H] in
theorem count [SecondCountableTopology H] (h : (L.proj.ker : Set G).Finite) :
    SecondCountableTopology G := by
  choose lift hl using L.onto
  choose U hu ho hi using fun x ↦ L.neighborhood h (lift x)
  have hh (x : H) : L.proj '' (U x) ∈ nhds x :=
    (L.openMap _ (ho x)).mem_nhds ⟨_,hu x,hl x⟩
  obtain ⟨S,hs,hS⟩ := TopologicalSpace.countable_cover_nhds hh
  have := hs.to_subtype
  have : Finite L.proj.ker := h.to_subtype
  let Y (p : S × L.proj.ker) := (fun g ↦ (p.2:G)*g) '' (U p.1)
  have hy (p) : IsOpen (Y p) := isOpenMap_mul_left _ _ (ho _)
  have hc (p) : Set.InjOn L.proj (Y p) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [map_mul,map_mul] at he
    exact congrArg ((p.2:G) * ·) (hi _ hx hy (mul_left_cancel he))
  have hv (p) : SecondCountableTopology (Y p) :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (L.cont.comp continuous_subtypeVal) (hc p).injective
      (L.openMap.domRestrict (hy p))).isEmbedding.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover hy ?_
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  obtain ⟨x,hx,u,hu,he⟩ := Set.mem_iUnion₂.mp (Set.eq_univ_iff_forall.mp hS (L.proj g))
  exact Set.mem_iUnion.mpr ⟨(⟨x,hx⟩,⟨g*u⁻¹,MonoidHom.mem_ker.mpr (by
    rw [map_mul,map_inv,he,mul_inv_cancel])⟩),u,hu,inv_mul_cancel_right _ _⟩

end Cover

namespace Native.Extension
variable {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {C : ClassicalSpace V₀} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [T2Space H] [T2Space G]

theorem count (hf : (D.cover.proj.ker : Set G).Finite) : SecondCountableTopology G := by
  have := D.model.count
  exact D.cover.count hf

end Native.Extension
end BMSZ.Analysis.Positive.ClassicalRoots
