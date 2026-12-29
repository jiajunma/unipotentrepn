import CombUnipotent.Homogeneous.StarEntry

/-! # The quaternionic geometric lift on one admissible line -/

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

open Stabilizer MYD.Theta

include hd hr ht hb hq vac hp hxs

theorem star_line_pair (hL : AC.OnGenerators L)
    (hw : Analysis.RootDensity.Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
    (hz : Analysis.RootDensity.Valid b P.gradingSignature.1 P.gradingSignature.2)
    (e : Cycle.Datum s ((source C xs).matrix a)) :
    (L (atom e), MYD.formula b xs C.gradingSignature P.gradingSignature
      (Finsupp.single (encode ((orbitRanks_placed C _).index s) (hb.dual hd)
        (star_correction vac) ⟨a,e⟩) 1)) ∈ paired (dualCover t) (orbitRanks P xs) b 1 := by
  let J := (orbitRanks_placed C (DualPart.momentDescent xs (finrank ℂ V))).index s
  have hcol := (source C xs).column a a.prop
  obtain ⟨E,⟨r⟩,hE,hU,hl⟩ := Cycle.Datum.spec (hb.dual hd) (J.slice a) hcol.nilpotent
    (star_correction vac) e
  have eq : Finsupp.single (encode J (hb.dual hd) (star_correction vac) ⟨a,e⟩) (1 : ℤ) =
      generator E := by rw [generator,hl]; rfl
  rw [eq]
  have hv := star_squares vac (hb.dual hd) hq hw hz
  refine pair_of_entries hd hr hv ht hb (target_star_correction vac) hL e _ ?_ ?_
  · have ht' : MYD.formula b xs C.gradingSignature P.gradingSignature =
        starTheta b xs P.gradingSignature
          (C.gradingSignature.1+C.gradingSignature.2-xs.tail.sum) := by
      cases b <;> first | rfl | contradiction
    rw [ht',C.gradingSignature_sum]
    exact starTheta_target hq hp hU (shape_of_fit (J.slice a) hcol hE)
      (P.gradingSignature_sum.trans hxs.symm) hb.row.allowed
  intro j z m h hm F hF hT
  exact star_quotient_entry hd hr hv ht hb hq vac hp r hE hU h hm hF hT

end BMSZ.Homogeneous
