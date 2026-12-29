import CombUnipotent.Homogeneous.MarkingPartners
import CombUnipotent.Analysis.IntegralMarkRules
import CombUnipotent.Analysis.IntegralMarkOrbitIncidence

/-! # Reading a matrix entry on the geometric quotient -/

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

include hd hr hb

theorem geom_incident_iff
    (hF : Fits P ((orbitRanks P xs).matrix j) F)
    (hE : Fits C ((source C xs).matrix a) E) :
    (AC.incident P C a j).Nonempty ↔ SYD.Descends F.unmark E.unmark := by
  have hx := ((orbitRanks_placed P xs).2 j j.prop).1
  have hy := ((orbitRanks_placed C _).2 a a.prop).1
  exact regular_incidence hb hd hx hy ((orbitRanks P xs).column j j.prop)
    ((source C xs).column a a.prop) hr hF hE (typed hb hx hF) (typed (hb.dual hd) hy hE)

include hv ht hc in
/-- The coefficient of a fitted marking on an incident pair is the indicator
of the full kernel and partner tests. -/
theorem marked_readAt (h : AC.Summand (lineGenerator e) t j v)
    (hm : (v,m) ∈ Stabilizer.paired (dualCover t) (orbitRanks P xs) b ν)
    (hf : f ∈ AC.incident P C a j) (hF : Fits P ((orbitRanks P xs).matrix j) F)
    (hT : MYD.Typed b F) :
    m F.marked = if ReadAt s t ν e.action F f then 1 else 0 := by
  have hz := summand_nonzero_at h hf (lineGenerator_scalar e) (lineGenerator_rank e)
  by_cases hn : v = 0
  · subst v
    rw [paired_zero hb hc hm,ite_eq_right (fun h ↦ (hz.mpr h.1) rfl)]
    rfl
  obtain ⟨d,rfl,he⟩ := summand_character hd hr hv ht hb e h hf hn
  have hx : HasColumns (P.momentLeft C f) xs := by
    rw [hf.2.1]
    exact (orbitRanks P xs).column j j.prop
  have hy : Below (P.momentRight C f) (DualPart.momentDescent xs (finrank ℂ V)) := by
    rw [hf.2.2]
    exact fun n ↦ ((source C xs).column a a.prop n).le
  have hk := full_image hd hr hx hy
  rw [paired_datum hb hc d hm,Finsupp.single_apply,ReadAt,and_iff_right (hz.mp hn),
    ← marking_probe_iff hd hb hc hf hk d he hF hT]
  split_ifs <;> rfl

end BMSZ.Homogeneous
