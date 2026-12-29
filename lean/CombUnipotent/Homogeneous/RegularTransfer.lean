import CombUnipotent.Homogeneous.LiftCone
import CombUnipotent.Homogeneous.TransferPositive
import CombUnipotent.AC.Native

/-! # The canonical integral lift at every regular descent, including the empty slice -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
open Fock OrbitFibre Orbit.Levi

include hd hr hs ht

theorem regular_transfer :
    AC.Joint.SingleValue s t xs ∧
      ∃! L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
        AC.KGroup (dualCover t) xs, AC.OnGenerators L := by
  by_cases h : (shape P xs).Nonempty
  · obtain ⟨k,α,β,c⟩ := AC.polarized_coordinates hd hr h
    let _ := (pullback α β).toAlgebra
    let _ := (pullback β α).toAlgebra
    obtain ⟨L,⟨_,hL⟩,_⟩ := AC.Joint.positive_map hs ht c (Native.actions c s t)
    exact ⟨AC.Joint.summand hs ht c,L,hL,fun _ hg ↦ AC.Joint.unique hs ht c hg hL⟩
  have none (j : (orbitRanks P xs).points) : False :=
    h ⟨_,(P.mem_p.mp (((orbitRanks_placed P xs).index t).slice j)).1,
      (orbitRanks P xs).column _ j.prop⟩
  refine ⟨fun _ j ↦ (none j).elim,0,?_,?_⟩
  · intro A
    exact ⟨fun _ ↦ 0,fun j ↦ (none j).elim,by simp⟩
  intro L hL
  have he : L.toIntLinearMap = 0 := by
    apply class_ext (P := Stabilizer.full s
      (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))))
    intro A
    obtain ⟨v,_,he⟩ := hL A
    exact he.trans (Finset.sum_eq_zero (fun j _ ↦ (none j).elim))
  exact congrArg LinearMap.toAddMonoidHom he

def geometricLift (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
    (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) :
    AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs :=
  (regular_transfer hd hr hs ht).2.choose

theorem geometricLift_spec : AC.OnGenerators (geometricLift hd hr hs ht) :=
  (regular_transfer hd hr hs ht).2.choose_spec.1

theorem geometricLift_mono : Monotone (geometricLift hd hr hs ht) :=
  monotone_on_generators _ (geometricLift_spec hd hr hs ht)

end BMSZ.Homogeneous
