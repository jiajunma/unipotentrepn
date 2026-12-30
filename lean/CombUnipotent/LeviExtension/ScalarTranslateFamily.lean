import CombUnipotent.LeviExtension.MatrixVectorRegular
import CombUnipotent.LeviExtension.RestrictionRegular

/-! # A family of left translates on both sheets -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

/-- In the translating variable, the inverse matrix is polynomial and
the inverse vacuum is a generator of the cover ring. -/
theorem scalar_translate_family (hs : ClassicalCover s) (a : G) {x : G → ℂ}
    (hx : x ∈ CoverRing.ring s) :
    (fun g k ↦ x (a * g⁻¹ * k)) ∈ regular (CoverRing.ring s) (G → ℂ) := by
  obtain ⟨p, q, hp, hq, he⟩ := split_sheets hs (regular_translate hs a hx)
  let L := LinearMap.mul ℂ (G → ℂ) (fun k ↦ s.vacuum k)
  let y : G → G → ℂ := fun g k ↦ p (g⁻¹ * k)
  let z : G → G → ℂ := fun g ↦ L (fun k ↦ q (g⁻¹ * k))
  let v := CoverRing.coord s (.inr false)
  have h : (fun g k ↦ x (a * g⁻¹ * k)) = y + v • z := by
    funext g k
    change x (a * g⁻¹ * k) = p (g⁻¹ * k) + s.vacuum g⁻¹ * (s.vacuum k * q (g⁻¹ * k))
    rw [mul_assoc, he, map_mul, mul_assoc]
  rw [h]
  exact (regular (CoverRing.ring s) (G → ℂ)).add_mem
    (matrix_vector_regular hp.translates.inv)
    (Submodule.smul_mem _ v (matrix_vector_regular (hq.translates.inv.post L)))

end BMSZ.Theory.LeviExtension.CompactBase
