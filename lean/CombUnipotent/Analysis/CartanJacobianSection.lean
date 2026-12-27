import CombUnipotent.Analysis.CartanJacobianGeometry

/-!
# From a closed Cartan decomposition to the regular section

Compactness is needed only for the angular variable. The radial
coordinate gives a continuous inverse on that factor.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Set MeasureTheory RootDensity

variable {G X : Type*} [TopologicalSpace G] [T2Space G] [TopologicalSpace X]

/-- A closed set of angular representatives may have several boundary
points representing the same orbit. Regular representatives must be
unique even against the boundary. -/
structure ClosedParameters {n : ℕ} (t : G → Coord n) (X : Type*) [TopologicalSpace X] where
  F : X × Coord n → G
  K : Set X
  compact : IsCompact K
  region : Set (Coord n)
  closed : IsClosed region
  D : Set (X × Coord n)
  openSet : IsOpen D
  subset : D ⊆ K ×ˢ region
  continuous : Continuous t
  forward : ContinuousOn F (K ×ˢ region)
  coord : ∀ x ∈ K ×ˢ region, t (F x) = x.2
  cover : ∀ g : G, ∃ x ∈ K ×ˢ region, F x = g
  unique : ∀ x ∈ D, ∀ y ∈ K ×ˢ region, F x = F y → x = y

namespace ClosedParameters
variable {n : ℕ} {t : G → Coord n} (P : ClosedParameters t X)

theorem closed_image (W : Set (X × Coord n)) (hw : IsClosed W) (hs : W ⊆ P.K ×ˢ P.region) :
    IsClosed (P.F '' W) := by
  have : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let z := fun p : P.K × G ↦ (p.1.val,t p.2)
  have hz : Continuous z := (continuous_subtypeVal.comp continuous_fst).prodMk (P.continuous.comp continuous_snd)
  have hF : ContinuousOn (P.F ∘ z) (z ⁻¹' W) :=
    P.forward.comp hz.continuousOn (fun _ hx ↦ hs hx)
  let A := {p : P.K × G | p ∈ z ⁻¹' W ∧ (P.F ∘ z) p = p.2}
  have hA : IsClosed A := (hw.preimage hz).isClosed_eq hF continuous_snd.continuousOn
  have he : P.F '' W = Prod.snd '' A := by
    ext g
    constructor
    · rintro ⟨⟨u,v⟩,hx,rfl⟩
      let p : P.K × G := (⟨u,(hs hx).1⟩,P.F (u,v))
      have hp : z p = (u,v) := Prod.ext rfl (P.coord _ (hs hx))
      exact ⟨p,⟨show z p ∈ W from hp.symm ▸ hx,congrArg P.F hp⟩,rfl⟩
    · rintro ⟨p,⟨hp,he⟩,rfl⟩
      exact ⟨z p,hp,he⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ hA

variable [T2Space X]

theorem opened {U : Set (X × Coord n)} (hu : IsOpen U) (hs : U ⊆ P.D) :
    IsOpen (P.F '' U) := by
  have he : (P.F '' U)ᶜ = P.F '' ((P.K ×ˢ P.region) \ U) := by
    ext g
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := P.cover g
      exact ⟨x,⟨hx,fun h' ↦ h ⟨x,h',he⟩⟩,he⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩ ⟨y,hy,he⟩
      exact hx' (P.unique _ (hs hy) _ hx he ▸ hy)
  rw [← isClosed_compl_iff,he]
  exact P.closed_image _ ((P.compact.isClosed.prod P.closed).sdiff hu) sdiff_subset

variable [Nonempty X]

omit [T2Space G] [T2Space X] in
theorem read : LeftInvOn (Function.invFunOn P.F P.D) P.F P.D :=
  InjOn.leftInvOn_invFunOn fun x hx y hy ↦ P.unique x hx y (P.subset hy)

theorem inverse : ContinuousOn (Function.invFunOn P.F P.D) (P.F '' P.D) := by
  refine continuousOn_iff'.mpr fun W hw ↦
    ⟨P.F '' (P.D ∩ W),P.opened (P.openSet.inter hw) inter_subset_left,?_⟩
  ext g
  constructor
  · rintro ⟨h,⟨x,hx,rfl⟩⟩
    change Function.invFunOn P.F P.D (P.F x) ∈ W at h
    rw [P.read hx] at h
    exact ⟨⟨x,⟨hx,h⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨hx,hw⟩,rfl⟩,h⟩
    exact ⟨show Function.invFunOn P.F P.D (P.F x) ∈ W by rwa [P.read hx],h⟩

def sectionData [MeasurableSpace G] [MeasurableSpace X] (h : Measurable P.F) :
    Section G (X × Coord n) where
  D := P.D
  F := P.F
  back := Function.invFunOn P.F P.D
  src := P.openSet
  tgt := P.opened P.openSet Subset.rfl
  read := P.read
  meas := h
  cont := P.forward.mono P.subset
  inv := P.inverse
  N := (P.K ×ˢ P.region) \ P.D
  Z := P.F
  boundary := P.forward.mono sdiff_subset

omit [Nonempty X] [T2Space G] [T2Space X] in
theorem missing : (P.F '' P.D)ᶜ ⊆ P.F '' ((P.K ×ˢ P.region) \ P.D) := by
  intro g hg
  obtain ⟨x,hx,he⟩ := P.cover g
  exact ⟨x,⟨hx,fun h' ↦ hg ⟨x,h',he⟩⟩,he⟩

end ClosedParameters
end BMSZ.Analysis.Polar
