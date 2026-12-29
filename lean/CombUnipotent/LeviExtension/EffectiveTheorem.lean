import CombUnipotent.LeviExtension.EffectiveSource
import CombUnipotent.LeviExtension.EffectiveFinite

/-! # Finite generation of the semisimple symbol over the target coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase Effective
open Analysis.SectionTen.Moment
variable {G S U V N : Type} [Group G] [CommRing S] [Algebra ℂ S]
  [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U] [Module.Finite S U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {s : Cover G Q}
  [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
  [IsScalarTower ℂ (Poly (middle Q E)) N]

/-- Every stable space of regular covariants is finite over the total coordinates.
The coefficient algebra can be the effective ring of the source or its Laurent
extension. The inverse action on the values need only be injective on the real Levi. -/
theorem semisimple_symbol_finite (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ U) (hi : ∀ h, Function.Injective (D h))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {c d : S} (hc : d*c = 1) (hg : Algebra.adjoin ℂ (Set.range φ ∪ {c,d}) = ⊤)
    (F : Submodule (target (wittSymbol hE s φ c) c d) (G → U))
    (hf : (F : Set (G → U)) ⊆ regular (CoverRing.ring s) U)
    (hw : ∀ y ∈ F, ∀ k (h : H), y (k * h.val) = D h (y k)) :
    Module.Finite (target (wittSymbol hE s φ c) c d) F := by
  have ht := inside_target (wittSymbol hE s φ c) c d
  have ha := second_mem (wittSymbol hE s φ c) c d
  have ho := witt_recovery hE s hx hn φ hφ hc ha ht
  have hr := constants_mem hE s φ (fun p h ↦ hφ p (hx p fun y _ ↦ h y))
    (first_mem _ c d) ha ht hg
  exact finite_of_recovery hE hs hl D hi (target_finite _ _ _) hr (orbit_mem s ho) F hf hw

end BMSZ.Theory.LeviExtension
