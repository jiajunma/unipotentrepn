import CombUnipotent.LeviExtension.EffectiveTheorem
import CombUnipotent.LeviExtension.EffectiveQuotient

/-! # The source itself at the unit parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

attribute [local instance] coeffModule

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
  (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
  [IsScalarTower ℂ (Poly (middle Q E)) N]

abbrev unitSymbol := wittSymbol hE s (projection (Poly (middle Q E)) N) 1

abbrev unitRing := target (unitSymbol hE s N) 1 1

variable {N s}

theorem unit_action (hx : Mixed.OnSlice hE.adapted.space N)
    (l : Coordinate V) (k : G) (x : N) :
    read l (unitSymbol hE s N k) • x =
      l ((s.rep k).conj (grading hE)) • x +
        (MvPolynomial.X ((l.comp (s.rep k).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) • x := by
  have : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  rw [unitSymbol,witt_entry hE s _ (fun p h ↦ projection_zero _ _ p (hx p fun y _ ↦ h y)),
    one_mul,add_smul,IsScalarTower.algebraMap_smul,projection_smul]

theorem unit_finite [Module.Finite (Poly (middle Q E)) N]
    (hs : ClassicalCover s) {H : Subgroup G} (hl : levi s E ⊓ s.realCompact ≤ H)
    (D : H → End ℂ N) (hi : ∀ h, Function.Injective (D h))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (F : Submodule (unitRing hE s N) (G → N))
    (hf : (F : Set (G → N)) ⊆ regular (CoverRing.ring s) N)
    (hw : ∀ y ∈ F, ∀ k (h : H), y (k * h.val) = D h (y k)) :
    Module.Finite (unitRing hE s N) F := by
  have : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  have := coeff_finite (Poly (middle Q E)) N
  exact semisimple_symbol_finite hE hs hl D hi hx hn (projection _ N)
    (projection_zero _ N) (one_mul _) (unit_generated _ N) F hf hw

end BMSZ.Theory.LeviExtension.Effective
