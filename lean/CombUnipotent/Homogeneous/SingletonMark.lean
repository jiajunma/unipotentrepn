import CombUnipotent.Homogeneous.LabelReading

/-! # Recognizing individual geometric orbit data from the marking -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

theorem fixedMarks_single_mem (z : fixedPoints C b xs) :
    fixedMarks hb xs (Finsupp.single z 1) ∈ markedFibre b xs C.gradingSignature := by
  rw [fixedMarks_single]
  apply fibreSpan_support (fixedMarks_fibre hb (Finsupp.single z 1))
  rw [fixedMarks_support,Finsupp.mem_support_iff,Finsupp.single_eq_same]
  exact one_ne_zero

theorem fixedMarks_single_iff (u : FixedData C b xs) :
    fixedMarks hb xs u ∈ markedFibre b xs C.gradingSignature ↔
      ∃ z, u = Finsupp.single z 1 := by
  constructor
  · rintro ⟨E,_,_,_,he⟩
    change Finsupp.single E.marked 1 = fixedMarks hb xs u at he
    have hu : u ≠ 0 := by
      intro h
      rw [h,map_zero] at he
      exact Finsupp.single_ne_zero.mpr one_ne_zero he
    obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr hu
    have hm := (fixedMarks_support hb u z).mpr hz
    rw [← he,Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hm
    refine ⟨z,fixedMarks_injective hb ?_⟩
    rw [← he,fixedMarks_single,hm]
  · rintro ⟨z,rfl⟩
    exact fixedMarks_single_mem hb z

theorem fixedValue_single_iff (u : FixedData C b xs) :
    fixedValue C b xs u ∈ classicalAOD (dataCover C b) xs ↔
      fixedMarks hb xs u ∈ markedFibre b xs C.gradingSignature := by
  rw [fixedMarks_single_iff]
  constructor
  · intro hu
    let z : classicalAOD (dataCover C b) xs := ⟨_,hu⟩
    exact ⟨z,fixedValue_injective hb (dataValue_single z).symm⟩
  · rintro ⟨z,rfl⟩
    rw [fixedValue,dataValue_single]
    exact z.property

end BMSZ.Homogeneous
