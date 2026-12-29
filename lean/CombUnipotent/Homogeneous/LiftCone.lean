import CombUnipotent.Homogeneous.OrbitAdmissibility
import CombUnipotent.Homogeneous.TransferGenerators

/-! # Nonnegative sums of admissible classes under the full geometric map -/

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
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  {p x : Module.End ℂ W} {y : Module.End ℂ V} {k : ℂ → H}

variable (ht : AC.ClassicalCover t) (hb : Realizes P b)
  {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
  {B : AC.Generator (dualCover t) xs}

variable (hs : AC.ClassicalCover s) {b' : Analysis.Kind} (hs' : Realizes C b')
  {E : onOrbit s (DualPart.momentDescent xs (finrank ℂ V))}
  {w : (orbitBundles (dualCover t) xs).K}

variable {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
    AC.KGroup (dualCover t) xs}
  (hL : AC.OnGenerators L)

include hd hr hv ht hb hL

theorem lift_line {a : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
    (e : Cycle.Datum s ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).matrix a)) :
    L (Stabilizer.atom e) ∈ Stabilizer.admissibleCone (dualCover t) (orbitRanks P xs) := by
  obtain ⟨v,hv',he⟩ := hL (lineGenerator e)
  change L ((Stabilizer.full s _).bundle (lineGenerator e)) ∈ _
  rw [he]
  exact AddSubmonoid.sum_mem _ (fun j _ ↦ summand_cone hd hr hv ht hb e (hv' j))

theorem lift_cone {x : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ Stabilizer.admissibleCone s
      (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V)))) :
    L x ∈ Stabilizer.admissibleCone (dualCover t) (orbitRanks P xs) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨_,e,rfl⟩ := hx
    exact lift_line hd hr hv ht hb hL e
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact AddSubmonoid.add_mem _ h g

include hs hs'

theorem lift_integral {x : (orbitBundles s (DualPart.momentDescent xs (finrank ℂ V))).K}
    (hx : x ∈ orbitCone s (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V)))) :
    transfer hs ht L x ∈ orbitCone (dualCover t) (orbitRanks P xs) := by
  apply (orbitCone_iff (dual_classical ht) hb
    ((orbitRanks_placed P xs).index (dualCover t)).slice _).mpr
  change classicalOrder (dual_classical ht) xs (transfer hs ht L x) ∈ _
  rw [transfer_at]
  exact lift_cone hd hr hv ht hb hL
    ((orbitCone_iff hs hs' ((orbitRanks_placed C _).index s).slice _).mp hx)

theorem lift_complex {z : Classes (orbitBundles s (DualPart.momentDescent xs (finrank ℂ V)))}
    (hz : z ∈ AddSubmonoid.closure
      (classicalAOD s (DualPart.momentDescent xs (finrank ℂ V)))) :
    transferComplex hs ht L z ∈ AddSubmonoid.closure (classicalAOD (dualCover t) xs) := by
  obtain ⟨x,hx,rfl⟩ := (complexCone_iff _).mp hz
  exact (complexCone_iff _).mpr
    ⟨_,lift_integral hd hr hv ht hb hs hs' hL hx,(transferComplex_tmul _ _ _ _ _).symm⟩

end BMSZ.Homogeneous
