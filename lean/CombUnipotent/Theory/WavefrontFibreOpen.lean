import CombUnipotent.Theory.WavefrontFibreIndex

/-! # A matrix of the induced complex shape lies on an open orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P)

theorem open_of_shape (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second ys ≤ finrank ℂ P) (hN : RealElement hp.adapted.space N)
    (hc : HasColumns N ys) (hy : Y ∈ hp.realInductionSet N)
    (ht : HasColumns Y (induceComplex s (finrank ℂ P) ys)) :
    OpenOrbit C Y (hp.realInductionSet N) := by
  obtain ⟨X,rfl⟩ := hp.coordinates.conj.surjective Y
  have he := Conjugate.of_preserves (C.rebase_preserves hp.coordinates) X
  let M := {N' | RealOrbit hp.adapted.space N N'}
  have hm : ∀ N' ∈ M, RealOrbit hp.adapted.space N N' := fun _ h ↦ h
  have hM : ∀ N' ∈ M, RealElement hp.adapted.space N' :=
    fun _ h ↦ (Parabolic.same_source h hN hc.kill).choose
  apply (he.open_iff (hp.coordinate_family hM)).mp
  apply (hp.wittData.family_open_iff (hp.adapted.row hs) hN hc.kill hm hc hk
    (by rwa [dim_radical_ker hN.skew hc])).mpr
  refine ⟨⟨X,(hp.coordinate_family hM X).mpr hy,RealOrbit.refl _ _⟩,?_⟩
  simpa using ht.conj hp.coordinates.symm

end BMSZ.Theory.WavefrontRow.Incidence
