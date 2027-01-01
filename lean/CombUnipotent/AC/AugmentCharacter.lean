import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentCancel
import CombUnipotent.AC.AugmentOperator

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The scalars of a commuting simple module form a character. -/
theorem exists_character (M : Pair s) (hf : FiniteDimensional ℂ M.E) (hm : CompactSimple M)
    (hc : Commuting M) : ∃ φ : G →* ℂ, ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x := by
  choose z hz using fun g => scalar_operator M hf hm hc g
  haveI : Nontrivial M.E := hm.1
  obtain ⟨x, hx⟩ : ∃ x : M.E, x ≠ 0 := exists_ne 0
  have hz1 : z 1 = 1 := by
    apply cancel_scalar M x hx
    calc
      z 1 • x = M.action.K 1 x := (hz 1 x).symm
      _ = (1 : ℂ) • x := by
        have h := congrArg (fun f : M.E →ₗ[ℂ] M.E => f x) (map_one M.action.K)
        simpa using h
  have hzmul : ∀ g h : G, z (g * h) = z g * z h := by
    intro g h
    apply cancel_scalar M x hx
    calc
      z (g * h) • x = M.action.K (g * h) x := (hz (g * h) x).symm
      _ = M.action.K g (M.action.K h x) := by
        have h' := congrArg (fun f : M.E →ₗ[ℂ] M.E => f x)
          (map_mul M.action.K g h)
        simpa using h'
      _ = z g • M.action.K h x := hz g _
      _ = z g • (z h • x) := congrArg (fun y => z g • y) (hz h x)
      _ = (z g * z h) • x := (mul_smul (z g) (z h) x).symm
  refine ⟨{ toFun := z, map_one' := hz1, map_mul' := hzmul }, ?_⟩
  intro g y
  exact hz g y

end BMSZ.AC.PacketDescent.Augmentation
