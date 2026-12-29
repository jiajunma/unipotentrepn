import CombUnipotent.AC.NilpotentIdeal
import CombUnipotent.Howe.CompactTests
import CombUnipotent.Analysis.IntegralCycleFamilyNilRanks

/-! # The rank cone and the algebraic compact multiplicity assertion -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open scoped Classical

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}

/-- These are rank tests only. The one-row diagram need not occur as
an orbit for the skew algebra. -/
theorem nilpotent_iff_ranks (x : Module.End ℂ V) :
    IsNilpotent x ↔ Below x (List.replicate (finrank ℂ V) 1) := by
  constructor
  · rintro ⟨m,hm⟩
    apply Cycle.Stabilizer.FamilyBounds.NilSupport.below
    apply LinearMap.ker_eq_top.mp
    exact top_unique ((LinearMap.ker_eq_top.mpr hm).symm.le.trans
      (Module.End.ker_pow_le_ker_pow_finrank _ _))
  intro h
  have hr : powerRank x (finrank ℂ V) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using h (finrank ℂ V))
  exact ⟨_,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)⟩

theorem nilIdeal_eq (Q : ClassicalSpace V) :
    nilIdeal Q = output Q (List.replicate (finrank ℂ V) 1) := by
  ext p
  exact ⟨fun hp x hx h ↦ hp x hx ((nilpotent_iff_ranks x).mpr h),
    fun hp x hx h ↦ hp x hx ((nilpotent_iff_ranks x).mp h)⟩

/-- Issue 237. Compact tests need no algebraicity hypothesis.
The input module need not have finite length. -/
def HC.NilpotentAdmissible (s : Cover G Q) : Prop :=
  ClassicalCover s → ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X)
    (F : Layers V X), Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) →
    (∀ y ∈ Symbols.support Q F.Gr, IsNilpotent y) →
    ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (τ : G →* Module.End ℂ Y), FiniteDimensional ℂ (compactMaps τ M.K)

end BMSZ.AC
