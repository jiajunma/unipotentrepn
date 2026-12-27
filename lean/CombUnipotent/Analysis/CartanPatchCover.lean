import CombUnipotent.Analysis.CartanPatchFormula

/-!
# Central covers and rank zero

Any open quotient homomorphism with compact kernel transfers the
radial formula. No lift of the angular section or choice of Haar
normalization on the kernel is required.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open RootDensity ClassicalSpace Set MeasureTheory Filter
open scoped Pointwise ENNReal

section Cover
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H]
  (π : G →* H) (hc : Continuous π) (ho : IsOpenMap π) (hs : Function.Surjective π)
  (hk : IsCompact (π.ker : Set G))

include hc ho hs hk in
theorem proper_quotient : IsProperMap π := by
  have he (S : Set G) : π ⁻¹' (π '' S) = S * (π.ker : Set G) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      refine mem_mul.mpr ⟨y,hy,y⁻¹ * x,MonoidHom.mem_ker.mpr ?_,mul_inv_cancel_left _ _⟩
      rw [map_mul,map_inv,h,inv_mul_cancel]
    · intro h
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp h
      exact ⟨y,hy,by rw [map_mul,MonoidHom.mem_ker.mp hz,mul_one]⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,?_,?_⟩
  · intro S hS
    rw [← isOpen_compl_iff,← image_preimage_eq (π '' S)ᶜ hs,preimage_compl,he]
    exact ho _ (hS.mul_right_of_isCompact hk).isOpen_compl
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [← image_singleton,he]
    exact isCompact_singleton.mul hk

variable [IsTopologicalGroup H] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] {R : Signature} {t : H → Coord R.rank}

/-- Transport with the actual pushforward Haar normalization. -/
def cover_haar (dg : Measure G) [dg.IsHaarMeasure] (ht : Measurable t)
    (F : ∀ (dh : Measure H) [dh.IsHaarMeasure], Symplectic.Formula R t dh) :
    Symplectic.Formula R (t ∘ π) dg := by
  have h : Tendsto π (cocompact G) (cocompact H) := by
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    exact ((proper_quotient π hc ho hs hk).isCompact_preimage hK).compl_mem_cocompact
  have : (dg.map π).IsHaarMeasure := Measure.isHaarMeasure_map dg π hc hs h
  let A := F (dg.map π)
  refine ⟨A.region,A.subset,A.meas,A.b,A.pos,?_⟩
  intro f hf hp
  exact (lintegral_map (hf.comp ht).ennreal_ofReal hc.measurable).symm.trans (A.integral f hf hp)

end Cover

section Compact
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

def zero_haar (hf : R.Fits C) (hn : M.Native) (hz : R.rank = 0)
    (dg : Measure G) [dg.IsHaarMeasure] : Symplectic.Formula R (M.coord R hf) dg := by
  have he : (M.compact : Set G) = univ := by
    refine eq_univ_of_forall fun x ↦ (M.coord_zero R hf x).mp ?_
    funext i
    have := i.isLt
    omega
  have : CompactSpace G := ⟨he ▸ hn.compact R hf⟩
  exact compact R dg hz _

end Compact
end BMSZ.Analysis.Polar
