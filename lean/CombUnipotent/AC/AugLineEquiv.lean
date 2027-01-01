import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineSurjective

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- A scalar compact simple module is linearly isomorphic to the complex line. -/
theorem scalar_equiv (M : Pair s) (hs : CompactSimple M) (φ : G →* ℂ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x) : Nonempty (ℂ ≃ₗ[ℂ] M.E) := by
  haveI : Nontrivial M.E := hs.1
  obtain ⟨x, hx⟩ := exists_ne (0 : M.E)
  exact ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ M.E x)
    ⟨smul_left_injective ℂ hx, scalar_span_surjective M hs φ hφ x hx⟩⟩

end BMSZ.AC.PacketDescent.Augmentation
