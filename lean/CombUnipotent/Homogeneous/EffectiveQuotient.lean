import CombUnipotent.Homogeneous.IncidentSource

/-! # An orbit-wise rank bound on the full effective cone -/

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
  (hb : Realizes P b)
  {a a' : (source C xs).points}

theorem entry_rank_bound (hL : AC.OnGenerators L)
    (hi : ∀ k, (AC.incident P C k j).Nonempty → k = i) (A : AC.Generator s ys) :
    ranks (dualCover t) xs (L (entryClass A)) j ≤ ranks s ys (entryClass A) i := by
  by_cases hn : (AC.incident P C A.base j).Nonempty
  · rw [← hi A.base hn,ranks_base]
    exact entry_rank_le hL A j
  rw [ranks_zero hL hn,ranks_entry,Finsupp.single_apply]
  split <;> simp

theorem quotient_bound (hL : AC.OnGenerators L)
    (hi : ∀ k, (AC.incident P C k j).Nonempty → k = i)
    (u : AC.KGroup s ys) (hu : 0 ≤ u) :
    ranks (dualCover t) xs (L u) j ≤ ranks s ys u i := by
  rw [Fibres.nonneg] at hu
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A,_,rfl⟩ := hx
    exact entry_rank_bound hL hi A
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,map_add,map_add]
    exact add_le_add hx hy

include hd hr hb in
theorem regular_rank_bound
    {T : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}
    (hT : AC.OnGenerators T) (hi : (AC.incident P C a j).Nonempty)
    (u : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V))) (hu : 0 ≤ u) :
    ranks (dualCover t) xs (T u) j ≤ ranks s _ u a :=
  quotient_bound hT (fun _ hk ↦ unique_source_orbit hd hr hb hk hi) u hu

end BMSZ.Homogeneous
