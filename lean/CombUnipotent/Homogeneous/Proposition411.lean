import CombUnipotent.Homogeneous.QuasiMarks

/-! # Proposition 4.11 on the geometric set (4.8) -/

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

open Counting.BlockSigns Stabilizer
variable (a d : Labels xs b C.gradingSignature)

variable (hq : Quasi xs (Counting.root b))

include hq in
theorem quasi_label_onto (z : fixedPoints C b (bvCols xs (Counting.root b))) :
    ∃ t, labelClass hb hi t = z.val := by
  have hm := fixedMarks_single_mem hb z
  rw [← (quasi_marks hi hq _).2] at hm
  obtain ⟨t,ht⟩ := hm
  refine ⟨t,?_⟩
  have he : labelExpansion hb hi t = Finsupp.single z 1 :=
    fixedMarks_injective hb ((labelExpansion_marks hb hi t).trans ht)
  rw [labelClass,he,fixedValue,dataValue_single]

include hq in
theorem proposition_4_11 :
    Function.Injective (labelClass hb hi) ∧
      Set.range (labelClass hb hi) =
        classicalAOD (dataCover C b) (bvCols xs (Counting.root b)) := by
  refine ⟨quasi_label_injective hb hi hq,Set.ext fun v ↦ ⟨?_,?_⟩⟩
  · rintro ⟨t,rfl⟩
    exact quasi_label_mem hb hi t hq
  · intro hv
    exact quasi_label_onto hb hi hq ⟨v,hv⟩

def quasiBijection : Labels xs b C.gradingSignature ≃
    fixedPoints C b (bvCols xs (Counting.root b)) :=
  Equiv.ofBijective (fun t ↦ ⟨labelClass hb hi t,quasi_label_mem hb hi t hq⟩) (by
    constructor
    · intro t u he
      exact (proposition_4_11 hb hi hq).1 (congrArg Subtype.val he)
    · intro z
      obtain ⟨t,ht⟩ := quasi_label_onto hb hi hq z
      exact ⟨t,Subtype.ext ht⟩)

theorem quasiBijection_apply : (quasiBijection hb hi hq a).val = labelClass hb hi a := rfl

end BMSZ.Homogeneous
