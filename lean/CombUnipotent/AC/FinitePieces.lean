import CombUnipotent.AC.OrbitTests
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # Finitely many compact complex orbits suffice on an arbitrary nilpotent subset -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


variable [FiniteDimensional ℂ V]

/-- The entry at `m` measures ends of strings of length at least `m+1`. -/
def endRanks (Q : ClassicalSpace V) (n : ℕ) (x : Module.End ℂ V) :
    Fin n → Bool → Fin (finrank ℂ V + 1) :=
  fun i s ↦ ⟨finrank ℂ (Q.kernelEnd x i.val (if s then 1 else -1)),
    Nat.lt_succ_of_le (Submodule.finrank_le _)⟩

theorem rows_of_endRanks {x y : Module.End ℂ V} {n : ℕ}
    (hx : x^n = 0) (hy : y^n = 0) (h : endRanks Q n x = endRanks Q n y) :
    SameRows Q Q x y := by
  have he (m : ℕ) (a : ℂ) (ha : a = 1 ∨ a = -1) :
      finrank ℂ (Q.kernelEnd x m a) = finrank ℂ (Q.kernelEnd y m a) := by
    rcases lt_or_ge m n with hm|hm
    · have ht (s : Bool) := congrArg Fin.val (congrFun (congrFun h ⟨m,hm⟩) s)
      rcases ha with rfl|rfl
      · exact ht true
      exact ht false
    rw [kernelEnd,kernelEnd,pow_eq_zero_of_le hm hx,pow_eq_zero_of_le hm hy,
      LinearMap.range_zero,inf_bot_eq,inf_bot_eq]
  intro m a ha
  have hu := Q.kernelEndPiece_add_finrank x m a
  rw [he _ _ ha,he m _ ha] at hu
  exact Nat.add_right_cancel (hu.trans (Q.kernelEndPiece_add_finrank y m a).symm)

/-- Issue 209. The representatives belong to the given subset in all cases. -/
theorem finite_pieces (Q : ClassicalSpace V) : FinitePieces Q := by
  intro n S hp hn
  let f : S → Fin n → Bool → Fin (finrank ℂ V + 1) := fun x ↦ endRanks Q n x.val
  choose g hg using fun i : Set.range f ↦ i.prop
  let t : Set.range f → Module.End ℂ V := fun i ↦ (g i).val
  refine ⟨Set.range t,Set.finite_range t,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (g i).prop
  intro x hx
  let i : Set.range f := ⟨f ⟨x,hx⟩,Set.mem_range_self _⟩
  have hy : t i ∈ S := (g i).prop
  refine ⟨_,Set.mem_range_self i,?_⟩
  exact (same_iff (hp hy) (hp hx) ⟨n,hn _ hy⟩ ⟨n,hn _ hx⟩).mp
    (rows_of_endRanks (hn _ hy) (hn _ hx) (hg i))

end BMSZ.AC.Boundary
