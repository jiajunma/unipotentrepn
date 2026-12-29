import CombUnipotent.Homogeneous.OrdinaryGenerator
import CombUnipotent.Homogeneous.StarGenerator

/-! # The two corrected vacuum prescriptions for the six pairs -/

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
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (hb : Realizes P b)
  (hw : Analysis.RootDensity.Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hz : Analysis.RootDensity.Valid b P.gradingSignature.1 P.gradingSignature.2)
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs) (hxs : xs.sum = finrank ℂ W)

open Stabilizer

/-- Characters for (9.31) and (9.32), using the two actual grading
signatures. The target on the orbit side is the dual cover. -/
def ThetaVacua (s : Cover G C) (t : Cover H P) (b : Analysis.Kind)
    (η : G →* ℂ) (ν : H →* ℂ) : Prop :=
  (∃ γ, b = ordinary γ ∧ Vacuum s t γ C.gradingSignature P.gradingSignature η ν) ∨
    quaternionic b ∧ η = 1 ∧ ν = 1 ∧ StarVacuum s t

variable (w : ThetaVacua s t b η ν)

include w

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem ThetaVacua.left : Correction s η := by
  rcases w with ⟨_,_,v⟩ | ⟨_,rfl,rfl,v⟩
  · exact correction v
  exact star_correction v

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem ThetaVacua.right : Correction (dualCover t) ν := by
  rcases w with ⟨_,_,v⟩ | ⟨_,rfl,rfl,v⟩
  · exact target_correction v
  exact target_star_correction v

include hd hb hw hz in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem ThetaVacua.squares : VacuumSquares s t C.gradingSignature P.gradingSignature := by
  rcases w with ⟨γ,rfl,v⟩ | ⟨hq,rfl,rfl,v⟩
  · exact ordinary_squares v hw hz
  exact star_squares v (hb.dual hd) hq hw hz

include hd hr ht hb hw hz hp hxs in
theorem ThetaVacua.line {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
      AC.KGroup (dualCover t) xs} (hL : AC.OnGenerators L)
    (e : Stabilizer.Data s (source C xs)) :
    (L (atom e.2), MYD.formula b xs C.gradingSignature P.gradingSignature
      (Finsupp.single (encode ((orbitRanks_placed C _).index s) (hb.dual hd) w.left e) 1)) ∈
        paired (dualCover t) (orbitRanks P xs) b ν := by
  rcases w with ⟨γ,rfl,v⟩ | ⟨hq,rfl,rfl,v⟩
  · exact ordinary_line_pair hd hr ht hb v hp hxs hL hw hz e.2
  exact star_line_pair hd hr ht hb hq v hp hxs hL hw hz e.2

end BMSZ.Homogeneous
