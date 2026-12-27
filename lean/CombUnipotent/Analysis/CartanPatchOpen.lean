import CombUnipotent.Analysis.CartanPatchOrbit

/-!
# Extension to every regular radius

The full compact group of angular parameters gives a closed projection.
The complement of the image of an open rectangle in the transverse
chart is the projection of a closed incidence set.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] {X : Type*} [TopologicalSpace X]

omit [IsTopologicalGroup G] [T2Space G] in
theorem turns (H : Seed C R) (M : C.MatrixModel G) (hf : R.Fits C) (g : G) :
    ∃ k, turn M k (H.radial M (M.coord R hf g)) = g := by
  obtain ⟨l,r,v,hv,rfl⟩ := H.decomposes M hf g
  refine ⟨(l⁻¹,r),?_⟩
  rw [M.coord_compact,H.coord M hf hv.1 hv.2]
  simp [turn]

namespace Patch
variable (A : Patch H M X) (hf : R.Fits C) (hn : M.Native)

include hf hn in
theorem rectangle_open {W : Set X} (hw : W ⊆ A.U) (hwo : IsOpen W)
    {T : Set (Coord R.rank)} (ht : T ⊆ ordered R \ walls R) (hto : IsOpen T) :
    IsOpen (A.param '' (W ×ˢ T)) := by
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (hn.compact R hf)
  let c := M.coord R hf
  have hc : Continuous c := hn.continuous_coord R hf
  let F := fun p : (M.compact × M.compact) × G ↦ turn M p.1 (H.radial M (c p.2))
  have hF : Continuous F := (turn_cont M).comp (continuous_fst.prodMk
    ((H.continuous M hn).comp (hc.comp continuous_snd)))
  let S := {p : (M.compact × M.compact) × G | F p = p.2} \
    (A.saturation W ×ˢ (c ⁻¹' T))
  have hs : IsClosed S := (isClosed_eq hF continuous_snd).sdiff
    ((A.opened W hw hwo).prod (hto.preimage hc))
  have he : (A.param '' (W ×ˢ T))ᶜ = Prod.snd '' S := by
    ext g
    have hg : c g ∈ ordered R := M.coord_ordered R hf g
    constructor
    · intro h
      obtain ⟨k,hk⟩ := H.turns M hf g
      refine ⟨(k,g),⟨hk,fun hh ↦ h ?_⟩,rfl⟩
      exact hk ▸ (A.rectangle hf W ht k hg).mpr hh
    · rintro ⟨⟨k,g⟩,⟨he,hn'⟩,rfl⟩ h
      apply hn'
      apply (A.rectangle hf W ht k hg).mp
      change turn M k (H.radial M (c g)) = g at he
      rwa [he]
  rw [← isClosed_compl_iff,he]
  exact isClosedMap_snd_of_compactSpace _ hs

include hf hn in
theorem open_on {W : Set (X × Coord R.rank)} (hw : IsOpen W) (hs : W ⊆ A.domain) :
    IsOpen (A.param '' W) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨⟨u,t⟩,ht,rfl⟩
  obtain ⟨U,T,hu,hu',hv,hv',h⟩ := mem_nhds_prod_iff'.mp (hw.mem_nhds ht)
  have hlu : U ⊆ A.U := fun x hx ↦ (hs (h (show (x,t) ∈ U ×ˢ T from ⟨hx,hv'⟩))).1
  have hlt : T ⊆ ordered R \ walls R :=
    fun y hy ↦ (hs (h (show (u,y) ∈ U ×ˢ T from ⟨hu',hy⟩))).2
  exact ⟨_,image_mono h,A.rectangle_open hf hn hlu hu hlt hv,⟨(u,t),⟨hu',hv'⟩,rfl⟩⟩

omit [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℂ V] in
theorem source : IsOpen A.domain := A.op.prod (regular_open R)

omit [T2Space G] in
theorem continuous (hn : M.Native) :
    ContinuousOn A.param (A.U ×ˢ (univ : Set (Coord R.rank))) := by
  let f := fun x : X × Coord R.rank ↦ (A.p x.1,H.radial M x.2)
  have hp : ContinuousOn (A.p ∘ Prod.fst) (A.U ×ˢ (univ : Set (Coord R.rank))) :=
    A.cont.comp continuous_fst.continuousOn (fun _ hx ↦ hx.1)
  have hf : ContinuousOn f (A.U ×ˢ (univ : Set (Coord R.rank))) :=
    hp.prodMk ((H.continuous M hn).comp continuous_snd).continuousOn
  change ContinuousOn (Function.uncurry (turn M) ∘ f) _
  exact (turn_cont M).comp_continuousOn hf

variable [Nonempty X]

include hf hn in
theorem inverse : ContinuousOn (Function.invFunOn A.param A.domain) (A.param '' A.domain) := by
  have hi := (A.inj hf).leftInvOn_invFunOn
  refine continuousOn_iff'.mpr fun W hw ↦
    ⟨A.param '' (A.domain ∩ W),A.open_on hf hn (A.source.inter hw) inter_subset_left,?_⟩
  ext g
  constructor
  · rintro ⟨h,⟨x,hx,rfl⟩⟩
    change Function.invFunOn A.param A.domain (A.param x) ∈ W at h
    rw [hi hx] at h
    exact ⟨⟨x,⟨hx,h⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨hx,hw⟩,rfl⟩,h⟩
    exact ⟨show Function.invFunOn A.param A.domain (A.param x) ∈ W by rwa [hi hx],h⟩

def sectionData [MeasurableSpace G] [MeasurableSpace X] (h : Measurable A.param) :
    Section G (X × Coord R.rank) where
  D := A.domain
  F := A.param
  back := Function.invFunOn A.param A.domain
  src := A.source
  tgt := A.open_on hf hn A.source Subset.rfl
  read := (A.inj hf).leftInvOn_invFunOn
  meas := h
  cont := (A.continuous hn).mono (fun _ hx ↦ ⟨hx.1,mem_univ _⟩)
  inv := A.inverse hf hn
  N := A.singular
  Z := A.param
  boundary := (A.continuous hn).mono (fun _ hx ↦ ⟨hx.1,mem_univ _⟩)

end Patch
end BMSZ.Analysis.Polar.Seed
