import CombUnipotent.Homogeneous.OrdinaryEntry

/-! # The ordinary geometric lift on one admissible line -/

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

variable {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
  AC.KGroup (dualCover t) xs}

open Stabilizer

include hd hr ht ho vac hp hxs

theorem ordinary_line_pair (hL : AC.OnGenerators L)
    (hw : Analysis.RootDensity.Valid (ordinary γ).dual C.gradingSignature.1 C.gradingSignature.2)
    (hz : Analysis.RootDensity.Valid (ordinary γ) P.gradingSignature.1 P.gradingSignature.2)
    (e : Cycle.Datum s ((source C xs).matrix a)) :
    (L (atom e), MYD.formula (ordinary γ) xs C.gradingSignature P.gradingSignature
      (Finsupp.single (encode ((orbitRanks_placed C _).index s) (ho.dual hd)
        (correction vac) ⟨a,e⟩) 1)) ∈ paired (dualCover t) (orbitRanks P xs) (ordinary γ) ν := by
  let J := (orbitRanks_placed C (DualPart.momentDescent xs (finrank ℂ V))).index s
  have hcol := (source C xs).column a a.prop
  obtain ⟨E,⟨r⟩,hE,hU,hl⟩ := Cycle.Datum.spec (ho.dual hd) (J.slice a) hcol.nilpotent
    (correction vac) e
  have eq : Finsupp.single (encode J (ho.dual hd) (correction vac) ⟨a,e⟩) (1 : ℤ) =
      generator E := by rw [generator,hl]; rfl
  rw [eq]
  have hv := ordinary_squares vac hw hz
  refine pair_of_entries hd hr hv ht ho (target_correction vac) hL e _ ?_ ?_
  · apply (quotient_table hd ho hp hxs).target
    rw [C.gradingSignature_sum]
    exact fibreSpan_mem ⟨E,hU,shape_of_fit (J.slice a) hcol hE,
      (signature_eq (J.slice a) hcol.nilpotent hE).symm,rfl⟩
  intro j z m h hm F hF hT
  exact ordinary_quotient_entry hd hr hv ht ho vac hp hxs r hE hU h hm hF hT

end BMSZ.Homogeneous
