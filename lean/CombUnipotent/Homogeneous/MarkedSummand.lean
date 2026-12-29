import CombUnipotent.Homogeneous.MarkingFibre

/-! # The marked reading of a single quotient on its specified orbit -/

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

include hb hc in
theorem paired_zero {m : MarkedCycle}
    (h : (0,m) ∈ paired (dualCover t) (orbitRanks P xs) b ν) :
    m = 0 := by
  let J := (orbitRanks_placed P xs).index (dualCover t)
  exact paired_unique J hb hc h (show (0,0) ∈ paired (dualCover t) (orbitRanks P xs) b ν from
    AddSubmonoid.zero_mem _) rfl

theorem paired_datum (d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j))
    (h : (atom d,m) ∈ paired (dualCover t) (orbitRanks P xs) b ν) :
    m = Finsupp.single (encode ((orbitRanks_placed P xs).index (dualCover t)) hb hc ⟨j,d⟩) 1 :=
  paired_unique ((orbitRanks_placed P xs).index (dualCover t)) hb hc h (paired_line hb ((orbitRanks_placed P xs).index (dualCover t)) hc ⟨j,d⟩)
    rfl

include hd hr hv ht hb hc

theorem marked_summand (h : AC.Summand (lineGenerator e) t j v)
    (hm : (v,m) ∈ paired (dualCover t) (orbitRanks P xs) b ν) :
    (v = 0 ∧ m = 0) ∨ ∃ d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j),
      v = atom d ∧
      m = Finsupp.single (encode ((orbitRanks_placed P xs).index (dualCover t)) hb hc ⟨j,d⟩) 1 := by
  rcases summand_admissible hd hr hv ht hb e h with rfl|⟨d,rfl⟩
  · exact Or.inl ⟨rfl,paired_zero hb hc hm⟩
  exact Or.inr ⟨d,rfl,paired_datum hb hc d hm⟩

theorem marked_summand_off {k : (orbitRanks P xs).points}
    (h : AC.Summand (lineGenerator e) t j v)
    (hm : (v,m) ∈ paired (dualCover t) (orbitRanks P xs) b ν)
    (hF : Fits P ((orbitRanks P xs).matrix k) F) (hne : j ≠ k) :
    m F.marked = 0 := by
  rcases marked_summand hd hr hv ht hb hc h hm with ⟨_,rfl⟩|⟨d,_,rfl⟩
  · rfl
  apply Finsupp.single_eq_of_ne
  intro he
  apply hne
  apply Subtype.ext
  let J := (orbitRanks_placed P xs).index (dualCover t)
  rw [← encode_orbit J hb hc ⟨j,d⟩,← he,forgetPoint_eq,orbit_of_fit J k hF]

end BMSZ.Homogeneous
