import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentMember
import CombUnipotent.AC.AugLineEquiv
import CombUnipotent.AC.AugLineCompat
import CombUnipotent.AC.AugLineRational
import CombUnipotent.AC.AugLineFlat
import CombUnipotent.AC.AugLineKernel

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The character of a scalar member passes the rational, tangent and kernel tests. -/
theorem character_tests (M : Pair s) (hm : Member (ideal Q) χ M) (φ : G →* ℂ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x) : BMSZ.AC.Rational s (scalar φ) ∧ Flat s φ ∧ ∀ g : G, s.rep g = 1 → φ g = χ g := by
  obtain ⟨hD, _, hs, hχ⟩ := (member_iff M).mp hm
  obtain ⟨e⟩ := scalar_equiv M hs φ hφ
  have he := scalar_equiv_compact M φ hφ e
  exact ⟨scalar_rational M φ e he, scalar_flat M hD φ e he,
    scalar_sector M hs.1 hχ φ hφ⟩

end BMSZ.AC.PacketDescent.Augmentation
