import CombUnipotent.Homogeneous.DoublingIncidence
import CombUnipotent.Homogeneous.RegularTransfer

/-! # Changing the length of the source column list for the geometric lift -/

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
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (he : ∀ n, (DualPart.momentDescent xs (finrank ℂ V)).getD n 0 = ys.getD n 0)

/-- The two uniqueness properties on the full integral groups. -/
def LiftUnique (s : Cover G C) (t : Cover H P) (ys xs : DualPart) : Prop :=
  (∀ (A : AC.Generator s ys) (j : (orbitRanks P xs).points),
    ∃! v : AC.KGroup (dualCover t) xs, AC.Summand A t j v) ∧
  ∃! L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs, AC.OnGenerators L

theorem lift_unique_eq {zs : DualPart}
    (h₁ : (orbitRanks C ys).points = (orbitRanks C zs).points)
    (h₂ : (orbitRanks C ys).matrix = (orbitRanks C zs).matrix) :
    LiftUnique s t ys xs ↔ LiftUnique s t zs xs := by
  unfold LiftUnique AC.OnGenerators AC.Summand AC.incident AC.relations AC.Generator
    AC.KGroup full groupAt
  rw [h₁,h₂]

theorem same_columns {x : Module.End ℂ V}
    (h : ∀ n, ys.getD n 0 = xs.getD n 0) :
    HasColumns x ys ↔ HasColumns x xs :=
  ⟨fun hy ↦ HalfFlag.of_height hy.nilpotent (fun n ↦ (h n).symm.trans (hy.height n)),
   fun hx ↦ HalfFlag.of_height hx.nilpotent (fun n ↦ (h n).trans (hx.height n))⟩

theorem same_indices (h : ∀ n, ys.getD n 0 = xs.getD n 0) :
    indices C ys = indices C xs := by
  ext j
  simp only [indices,Set.mem_ofPred_eq,same_columns h]

theorem same_source_table (h : ∀ n, ys.getD n 0 = xs.getD n 0) :
    (orbitRanks C ys).points = (orbitRanks C xs).points ∧
    (orbitRanks C ys).matrix = (orbitRanks C xs).matrix := by
  constructor
  · ext j
    rw [orbitRanks_mem,orbitRanks_mem,same_indices h]
  funext j
  let r := fun p : Module.End ℂ V → Prop ↦ if e : ∃ x, p x then e.choose else 0
  change r (fun x ↦ x ∈ C.p ∧ HasColumns x ys ∧
    ∃ E : ILS, Fits C x E ∧ SYD.point E.unmark = j) =
    r (fun x ↦ x ∈ C.p ∧ HasColumns x xs ∧
    ∃ E : ILS, Fits C x E ∧ SYD.point E.unmark = j)
  simp only [same_columns h]

include hd hr hs ht he in
theorem padded_transfer : LiftUnique s t ys xs := by
  obtain ⟨h₁,h₂⟩ := same_source_table (C := C) he
  exact (lift_unique_eq h₁ h₂).mp (regular_transfer hd hr hs ht)

end BMSZ.Homogeneous
