import CombUnipotent.Homogeneous.VacuumTransfer
import CombUnipotent.Analysis.IntegralCycleReflectionLaw

/-! # Faithfulness and sheets of the normalized classical group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]

open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic
variable {u : Cover (group C b) C}
  (hu : u.rep = (SquareRoot.cover C b 0).rep)
  (hc : Correction u (SquareRoot.root C b))

include hu hc

theorem covered_faithful : Function.Injective (fun g ↦ (u.rep g,u.vacuum g)) := by
  intro g k he
  have hm := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  change u.rep g = u.rep k at hm
  change u.vacuum g = u.vacuum k at hv
  apply SquareRoot.ext C b
  · apply Subtype.ext
    rw [hu] at hm
    exact hm
  obtain ⟨m,h⟩ := hc
  apply mul_left_cancel₀ (char_nonzero u.vacuum g)
  rw [h,hm,hv,h]

theorem covered_sheet : AC.Sheet u := by
  by_cases hb : b = .M
  · subst b
    have hr : u.rep (deck C) = 1 := by rw [hu]; rfl
    refine Or.inr ⟨deck C,hr,?_,?_,deck_central C⟩
    · obtain ⟨m,h⟩ := hc
      have hv := h (deck C)
      have hi : gradeDet C 1 1 = 1 := detOn_id (fun _ _ ↦ rfl)
      rw [hr,hi,one_zpow,show SquareRoot.root C .M (deck C) = -1 from rfl] at hv
      simpa using congrArg Neg.neg hv
    apply SquareRoot.ext C .M
    · rw [map_mul,map_one,show projection C .M (deck C) = 1 from rfl,one_mul]
    rw [map_mul,map_one,show SquareRoot.root C .M (deck C) = -1 from rfl]
    simp
  obtain ⟨m,h⟩ := hc
  obtain ⟨p,hp⟩ := grade_zpow u m
  refine Or.inl ⟨p,fun g ↦ ?_⟩
  rw [hp,← h,SquareRoot.trivial C b hb,MonoidHom.one_apply,mul_one]

end BMSZ.Homogeneous
