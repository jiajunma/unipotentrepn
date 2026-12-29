import CombUnipotent.Homogeneous.CoverMatrixPoint
import CombUnipotent.AC.Annihilator

/-! # Selecting the lift with the prescribed vacuum coordinate -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
variable {χ : coverRing s →ₐ[ℂ] ℂ} {L : Module.End ℂ V}

/-- In the linear case the vacuum is fixed by the matrix. In the
other case its square is fixed, and the central involution changes
its sign without changing any matrix coefficient. -/
theorem vacuum_lift (hs : AC.ClassicalCover s) {g : G}
    (h : VectorValue χ (fun u ↦ (s.rep u).toLinearMap) (s.rep g).toLinearMap)
    {z : ℂ} (hz : HasValue χ (fun u ↦ s.vacuum u) z) :
    ∃ t : G, s.rep t = s.rep g ∧ s.vacuum t = z := by
  rcases hs.sheets with ⟨p,hp⟩ | ⟨k,hk,hv,_⟩
  · exact ⟨g,rfl,(hp g).symm.trans ((matrix_value h p).of_eq hz hp)⟩
  obtain ⟨p,hp⟩ := hs.square
  have he : s.vacuum g ^ 2 = z ^ 2 := by
    rw [← hp g,pow_two z]
    exact (matrix_value h p).of_eq (hz.mul hz) (fun u ↦ (hp u).trans (pow_two _))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact ⟨g,rfl,he⟩
  exact ⟨k*g,by rw [map_mul,hk,one_mul],by rw [map_mul,hv,he,neg_mul_neg,one_mul]⟩

theorem inverse_vacuum_value {g : G}
    (h : HasValue χ (fun u ↦ s.vacuum u) (s.vacuum g)) :
    HasValue χ (fun u ↦ s.vacuum u⁻¹) (s.vacuum g⁻¹) := by
  let z := χ ⟨_,vacuum_inv_mem s⟩
  have hz : HasValue χ (fun u ↦ s.vacuum u⁻¹) z := ⟨_,rfl⟩
  have he : s.vacuum g * z = 1 :=
    (h.mul hz).of_eq (HasValue.constant _ _)
      (fun u ↦ by rw [← map_mul,mul_inv_cancel,map_one])
  have hg : s.vacuum g * s.vacuum g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  exact (mul_left_cancel₀ (left_ne_zero_of_mul (hg.symm ▸ one_ne_zero)) (he.trans hg.symm)) ▸ hz

end BMSZ.Homogeneous
