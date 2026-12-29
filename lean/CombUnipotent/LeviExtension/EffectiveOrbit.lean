import CombUnipotent.LeviExtension.EffectiveRegular
import CombUnipotent.LeviExtension.EffectiveWitt
import CombUnipotent.LeviExtension.WittBase

/-! # Bilinear entries of the grading and regularity of inverse conjugation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment OrbitFibre
variable {G S V : Type} [Group G] [CommRing S] [Algebra ℂ S]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} (s : Cover G Q)

omit [FiniteDimensional ℂ V] in
theorem orbit_mem {a : End ℂ V} {T : Subalgebra ℂ (G → S)}
    (ho : inside T (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj a)) :
    ∀ f ∈ orbitAlgebra s a, promote G S f ∈ T := by
  change orbitAlgebra s a ≤ T.comap (promote G S)
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  let l : Dual ℂ (End ℂ V) := (Q.B.flip i.2).comp (LinearMap.applyₗ i.1)
  change promote G S (entry s a i) ∈ T
  have he : promote G S (entry s a i) =
      fun g ↦ read l ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj a) := by
    funext g
    change algebraMap ℂ S (entry s a i g) = _
    rw [entry_conj,read_pure,← Algebra.algebraMap_eq_smul_one]
    rfl
  rw [he]
  exact ho l

theorem inverse_regular (l : Coordinate V) (y : End ℂ V) :
    (fun g ↦ l (((s.rep g).conjAlgEquiv ℂ).symm y)) ∈ CoverRing.ring s := by
  apply matrix_regular
  let m : End ℂ V →ₗ[ℂ] End ℂ V →ₗ[ℂ] End ℂ V := LinearMap.llcomp ℂ V V V
  have h := (MatrixMap.pair m (MatrixMap.matrix s).inv ((MatrixMap.matrix s).post (m y))).post l
  simp only [map_inv] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
