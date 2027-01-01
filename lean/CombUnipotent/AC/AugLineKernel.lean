import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentCancel

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The character agrees everywhere on the projection kernel. -/
theorem scalar_sector (M : Pair s) (hn : Nontrivial M.E) (hχ : Sector χ M) (φ : G →* ℂ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x) : ∀ g : G, s.rep g = 1 → φ g = χ g := by
  letI : Nontrivial M.E := hn
  obtain ⟨x, hx⟩ := exists_ne (0 : M.E)
  intro g hg
  exact cancel_scalar M x hx ((hφ g x).symm.trans (hχ g hg x))

end BMSZ.AC.PacketDescent.Augmentation
