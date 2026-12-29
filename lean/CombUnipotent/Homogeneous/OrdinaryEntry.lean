import CombUnipotent.Homogeneous.OrdinaryReadAt
import CombUnipotent.Analysis.IntegralCycleEntries

/-! # Ordinary entries on the actual stabilizer classes -/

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

variable (ho : Realizes P (ordinary γ))
  (vac : Vacuum s t γ C.gradingSignature P.gradingSignature η ν)
  (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
  (hxs : xs.sum = finrank ℂ W)

include hd ho hp hxs

theorem quotient_table :
    MYD.Theta.Pullback γ xs C.gradingSignature P.gradingSignature
      (MYD.formula (ordinary γ) xs C.gradingSignature P.gradingSignature) := by
  rw [formula_ordinary]
  exact MYD.Theta.ordinary_matrix hp (ho.dual hd).row.allowed ho.row.allowed
    (P.gradingSignature_sum.trans hxs.symm)

include hr vac hv ht in
/-- The full entry formula also covers the empty joint fibre. -/
theorem ordinary_quotient_entry (r : Reading s ((source C xs).matrix a) E η e.action)
    (hE : Fits C ((source C xs).matrix a) E) (hU : MYD.Typed (ordinary γ).dual E)
    (h : AC.Summand (lineGenerator e) t j v)
    (hm : (v,m) ∈ Stabilizer.paired (dualCover t) (orbitRanks P xs) (ordinary γ) ν)
    (hF : Fits P ((orbitRanks P xs).matrix j) F) (hT : MYD.Typed (ordinary γ) F) :
    m F.marked = MYD.formula (ordinary γ) xs C.gradingSignature P.gradingSignature
      (generator E) F.marked := by
  have hc := Stabilizer.target_correction vac
  have hy := ((orbitRanks_placed C _).2 a a.prop).1
  have hx := ((orbitRanks_placed P xs).2 j j.prop).1
  have hcy := (source C xs).column a a.prop
  have hcx := (orbitRanks P xs).column j j.prop
  have hs := shape_of_fit hy hcy hE
  rw [← C.gradingSignature_sum] at hs
  rw [(quotient_table hd ho hp hxs).generator_coeff hU hs
    (signature_eq hy hcy.nilpotent hE).symm hT (shape_of_fit hx hcx hF)
    (signature_eq hx hcx.nilpotent hF).symm]
  by_cases hi : (AC.incident P C a j).Nonempty
  · obtain ⟨f,hf⟩ := hi
    rw [marked_readAt hd hr hv ht ho hc h hm hf hF hT]
    exact if_congr (ordinary_readAt hd hr ho vac hf.1 hf.2.1 hf.2.2 hcx hcy e r hE hF hU hT)
      rfl rfl
  have hz := h.1 hi
  subst v
  rw [paired_zero ho hc hm,ite_eq_right (fun h ↦ hi ((geom_incident_iff hd hr ho hF hE).mpr h.1))]
  rfl

end BMSZ.Homogeneous
