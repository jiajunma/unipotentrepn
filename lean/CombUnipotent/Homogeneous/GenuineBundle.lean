import CombUnipotent.Homogeneous.KernelSign

/-! # Detection of genuineness at the chosen orbit point -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

variable {O : OrbitRanks V xs} {i : O.points}
  {X : Type} [AddCommGroup X] [Module ℂ X]

def GenuineBundle (E : ClassicalBundle O s) : Prop :=
  ∀ k ∈ s.rep.ker, ∀ y v, E.action.act k y v = s.vacuum k • v

omit [FiniteDimensional ℂ V] in
theorem bundle_kernel_scalar (hs : AC.ClassicalCover s) (E : ClassicalBundle O s)
    {k : G} (hk : k ∈ s.rep.ker) (c : ℂ) :
    (∀ y v, E.action.act k y v = c • v) ↔ ∀ v, E.action.act k E.basepoint v = c • v := by
  refine ⟨fun h ↦ h _,fun h y v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := E.coset_onto y
  obtain ⟨v,rfl⟩ := E.fibre_onto x v
  have he : E.atCoset k = E.basepoint := (E.base_transport k).symm.trans
    (stabilizer_fixes (⟨k,kernel_le s O E.base hk⟩ : Stabilizer.groupAt s O E.base))
  rw [← E.acts,kernel_central hs hk,E.acts,he,h,map_smul]

theorem genuine_fibre_iff (hs : AC.ClassicalCover s) (E : ClassicalBundle O s) :
    GenuineBundle E ↔ GenuineFibre s O E.base E.action.isotropy :=
  forall_congr' fun _ ↦ forall_congr' fun hk ↦ bundle_kernel_scalar hs E hk _

omit [FiniteDimensional ℂ V] in
theorem GenuineFibre.equiv_iff {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {ρ : Stabilizer.groupAt s O i →* Module.End ℂ X}
    {τ : Stabilizer.groupAt s O i →* Module.End ℂ Y}
    (e : X ≃ₗ[ℂ] Y) (he : ∀ g v, e (ρ g v) = τ g (e v)) :
    GenuineFibre s O i ρ ↔ GenuineFibre s O i τ := by
  constructor
  · intro h g hg v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [← he,h g hg,map_smul]
  intro h g hg x
  apply e.injective
  rw [he,h g hg,map_smul]

end BMSZ.Homogeneous
