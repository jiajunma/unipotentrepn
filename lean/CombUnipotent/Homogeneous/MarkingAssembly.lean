import CombUnipotent.Homogeneous.MarkedSummand

/-! # Recovering the geometric lift from its coefficients on the specified representatives -/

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

open Orbit.MYD _root_.ILS
variable {γ : RootType} {E F : ILS} {η : G →* ℂ} {ν : H →* ℂ}
  {a : (source C xs).points}
  {e : Cycle.Datum s ((source C xs).matrix a)}
  {d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j)}
  {v : AC.KGroup (dualCover t) xs}
  {m : MarkedCycle}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (ht : AC.ClassicalCover t) (hb : Realizes P b)
  (hc : Correction (dualCover t) ν)

open Stabilizer

include hd hr hv ht hb hc

theorem pair_of_entries
    {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
      AC.KGroup (dualCover t) xs} (hL : AC.OnGenerators L)
    (e : Cycle.Datum s ((source C xs).matrix a))
    (w : MarkedCycle) (hw : w ∈ fibreSpan b xs P.gradingSignature)
    (he : ∀ (j : (orbitRanks P xs).points) (z : AC.KGroup (dualCover t) xs)
      (u : MarkedCycle), AC.Summand (lineGenerator e) t j z →
      (z,u) ∈ paired (dualCover t) (orbitRanks P xs) b ν →
      ∀ F : ILS, Fits P ((orbitRanks P xs).matrix j) F → MYD.Typed b F →
        u F.marked = w F.marked) :
    (L (atom e),w) ∈ paired (dualCover t) (orbitRanks P xs) b ν := by
  obtain ⟨z,hz,eq⟩ := hL (lineGenerator e)
  let J := (orbitRanks_placed P xs).index (dualCover t)
  choose u hu using fun j ↦ paired_exists hb J hc (summand_cone hd hr hv ht hb e (hz j))
  have hm : (L (atom e),∑ j, u j) ∈ paired (dualCover t) (orbitRanks P xs) b ν := by
    change (L ((full s _).bundle (lineGenerator e)),_) ∈ _
    rw [eq]
    exact pair_sum _ (fun j _ ↦ hu j)
  suffices (∑ j, u j) = w by rwa [this] at hm
  apply fibre_ext (paired_span hm) hw
  intro F hF hshape hsig
  obtain ⟨j,hf⟩ := marking_orbit hb hF hshape hsig
  rw [sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact he j _ _ (hz j) (hu j) F hf hF
  exact fun k _ hk ↦ marked_summand_off hd hr hv ht hb hc (hz k) (hu k) hf hk

end BMSZ.Homogeneous
