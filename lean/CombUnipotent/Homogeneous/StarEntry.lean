import CombUnipotent.Homogeneous.StarSurvival
import CombUnipotent.Analysis.IntegralCycleEntries

/-! # Quaternionic coefficients on the geometric quotient -/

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

variable (hq : quaternionic b) (vac : StarVacuum s t)
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
  (hxs : xs.sum = finrank ℂ W)

variable {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
  AC.KGroup (dualCover t) xs}

include hd hr hb hq vac hp ht hv

theorem star_quotient_entry (r : Reading s ((source C xs).matrix a) E 1 e.action)
    (hE : Fits C ((source C xs).matrix a) E) (hU : MYD.Typed b.dual E)
    (h : AC.Summand (lineGenerator e) t j v)
    (hm : (v,m) ∈ Stabilizer.paired (dualCover t) (orbitRanks P xs) b 1)
    (hF : Fits P ((orbitRanks P xs).matrix j) F) (hT : MYD.Typed b F) :
    m F.marked = MYD.formula b xs C.gradingSignature P.gradingSignature (generator E) F.marked := by
  have hc := Stabilizer.target_star_correction vac
  rw [star_entry hq hp hE hF hT hU]
  have hi := geom_incident_iff hd hr hb hF hE
  by_cases h' : (AC.incident P C a j).Nonempty
  · rw [ite_eq_left (hi.mp h')]
    obtain ⟨f,hf⟩ := h'
    have hk := star_survival hd hr hb hq vac hf.1 hf.2.1 hf.2.2
      ((orbitRanks P xs).column j j.prop) ((source C xs).column a a.prop) e r
    have hn := (summand_nonzero_at h hf (lineGenerator_scalar e) (lineGenerator_rank e)).mpr hk
    obtain ⟨d,rfl,_⟩ := summand_character hd hr hv ht hb e h hf hn
    rw [paired_datum hb hc d hm,star_marking hb hq d hc hF hT,Finsupp.single_eq_same]
  have hz := h.1 h'
  subst v
  rw [paired_zero hb hc hm,ite_eq_right (mt hi.mpr h')]
  rfl

end BMSZ.Homogeneous
