import CombUnipotent.AC.SaturatedVariety

/-! # The full isometry core preserves PBW variety dimension -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Counting.Continuation AV AV.DualSpace
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical
open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Symbols
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  (J : TwoSidedIdeal (algebra Q))

def core : TwoSidedIdeal (algebra Q) :=
  ⨅ g : Q.isometryGroup, translate g J

theorem mem_core (u : algebra Q) :
    u ∈ core J ↔ ∀ g : Q.isometryGroup, twist g u ∈ J := by
  simp only [core,TwoSidedIdeal.mem_iInf,mem_translate]

theorem core_le : core J ≤ J := by
  intro u hu
  have h := (mem_core J u).mp hu 1
  rwa [twist_one] at h

theorem core_stable (g : Q.isometryGroup) (u : algebra Q) (hu : u ∈ core J) :
    twist g u ∈ core J := by
  rw [mem_core]
  intro k
  rw [← twist_mul]
  exact (mem_core J u).mp hu (k*g)

def StableOver (K : Set (algebra Q)) (I : TwoSidedIdeal (algebra Q)) : Prop :=
  I ≠ ⊤ ∧ K ⊆ I ∧ ∀ g : Q.isometryGroup, ∀ u ∈ I, twist g u ∈ I

theorem core_over {K : Set (algebra Q)}
    (hs : ∀ g : Q.isometryGroup, ∀ u ∈ K, twist g u ∈ K)
    (hp : J ≠ ⊤) (h : K ⊆ J) : StableOver K (core J) := by
  refine ⟨ne_top_of_le_ne_top hp (core_le J),?_,core_stable J⟩
  exact fun u hu ↦ (mem_core J u).mpr fun g ↦ h (hs g u hu)

variable [FiniteDimensional ℂ V]

theorem core_variety :
    (enveloping (matrixLie Q)).variety (core J) =
      ⋃ g : Q.isometryGroup, dual g '' (enveloping (matrixLie Q)).variety J := by
  rw [core,variety_iInf _ _ (finite_conjugates Q J)]
  exact congrArg Set.iUnion (funext fun g ↦ variety_translate g J)

theorem core_dimension :
    dim ((enveloping (matrixLie Q)).variety (core J)) =
      dim ((enveloping (matrixLie Q)).variety J) := by
  refine le_antisymm ?_ (dim_mono ((enveloping _).antitone (core_le J)))
  rw [core_variety]
  exact ClassicalOrbit.saturation_dim J

theorem greatest_dimension {K : Set (algebra Q)}
    (hs : ∀ g : Q.isometryGroup, ∀ u ∈ K, twist g u ∈ K)
    {M : TwoSidedIdeal (algebra Q)} (hM : IsGreatest {I | StableOver K I} M)
    (hp : J ≠ ⊤) (h : K ⊆ J) :
    dim ((enveloping (matrixLie Q)).variety M) ≤
      dim ((enveloping (matrixLie Q)).variety J) := by
  rw [← core_dimension J]
  exact dim_mono ((enveloping _).antitone (hM.2 (core_over J hs hp h)))

end BMSZ.AC.Isometry
