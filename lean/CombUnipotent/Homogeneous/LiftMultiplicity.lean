import CombUnipotent.Homogeneous.LiftCone

/-! # The rank at every target orbit in (4.19) -/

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

variable {a : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
  (e : Cycle.Datum s ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).matrix a))
  {v : AC.KGroup (dualCover t) xs}

/-- The joint fibre is nonempty and its source kernel has trivial twisted action. -/
def occurs (e : Cycle.Datum s ((orbitRanks C ys).matrix i))
    (j : (orbitRanks P xs).points) : Prop :=
  ∃ f ∈ AC.incident P C i j, Survives s f e.action

include hd hr hv ht hb

theorem summand_rank (h : AC.Summand (lineGenerator e) t j v) :
    (Stabilizer.full (dualCover t) (orbitRanks P xs)).weak v =
      if occurs e j then Finsupp.single j 1 else 0 := by
  have he : v ≠ 0 ↔ occurs e j :=
    summand_nonzero_iff h (lineGenerator_scalar e) (lineGenerator_rank e)
  split
  · rename_i hx
    obtain ⟨d,rfl⟩ := (summand_admissible hd hr hv ht hb e h).resolve_left (he.mpr hx)
    exact Stabilizer.weak_atom d
  rename_i hx
  rw [not_not.mp (mt he.mp hx),map_zero]

variable {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
    AC.KGroup (dualCover t) xs}
  (hL : AC.OnGenerators L)

include hL

theorem lift_rank (j : (orbitRanks P xs).points) :
    (Stabilizer.full (dualCover t) (orbitRanks P xs)).weak (L (Stabilizer.atom e)) j =
      if occurs e j then 1 else 0 := by
  obtain ⟨u,hu,eq⟩ := hL (lineGenerator e)
  change (Stabilizer.full (dualCover t) (orbitRanks P xs)).weak
    (L ((Stabilizer.full s _).bundle (lineGenerator e))) j = _
  rw [eq,map_sum,sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [summand_rank hd hr hv ht hb e (hu j)]
    split <;> simp
  intro k _ h
  rw [summand_rank hd hr hv ht hb e (hu k)]
  split
  · exact Finsupp.single_eq_of_ne h.symm
  rfl

theorem lift_line_nonzero :
    L (Stabilizer.atom e) ≠ 0 ↔ ∃ j : (orbitRanks P xs).points, occurs e j := by
  constructor
  · intro hn
    by_contra h
    apply hn
    have hp := Stabilizer.admissible_nonneg (lift_line hd hr hv ht hb hL e)
    apply ((Stabilizer.full (dualCover t) (orbitRanks P xs)).weak_effective
      ((Fibres.nonneg _).mp hp)).2
    ext j
    rw [lift_rank hd hr hv ht hb e hL j,ite_eq_right (fun hj ↦ h ⟨j,hj⟩)]
    rfl
  rintro ⟨j,hj⟩ he
  have h := lift_rank hd hr hv ht hb e hL j
  rw [he,map_zero,ite_eq_left hj,zero_apply] at h
  exact zero_ne_one h

end BMSZ.Homogeneous
