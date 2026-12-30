import CombUnipotent.LeviExtension.EffectiveTheorem
import CombUnipotent.LeviExtension.EffectiveLaurent

/-! # The full source after adjoining an invertible split parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

attribute [local instance] coeffModule

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
  (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
  [IsScalarTower ℂ (Poly (middle Q E)) N]

abbrev laurentSymbol := wittSymbol hE s (extension (Poly (middle Q E)) N) (T 1)

abbrev laurentRing := target (laurentSymbol hE s N) (T 1) (T (-1))

abbrev laurentValues (P : Type) [CommRing P] (U : Type) [AddCommGroup U] [Module P U] :=
  punctured P U ⊗[coeff P U] U

variable {N s}

theorem laurent_finite [Module.Finite (Poly (middle Q E)) N]
    (hs : ClassicalCover s) {H : Subgroup G} (hl : levi s E ⊓ s.realCompact ≤ H)
    (D : H → End ℂ (laurentValues (Poly (middle Q E)) N))
    (hi : ∀ h, Function.Injective (D h)) (hx : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (F : Submodule (laurentRing hE s N) (G → laurentValues (Poly (middle Q E)) N))
    (hf : (F : Set (G → laurentValues (Poly (middle Q E)) N)) ⊆
      regular (CoverRing.ring s) (laurentValues (Poly (middle Q E)) N))
    (hw : ∀ y ∈ F, ∀ k (h : H), y (k * h.val) = D h (y k)) :
    Module.Finite (laurentRing hE s N) F := by
  have := punctured_finite (Poly (middle Q E)) N
  exact semisimple_symbol_finite hE hs hl D hi hx hn (extension _ N)
    (extension_zero _ N) (parameter_unit _ N) (punctured_generated _ N) F hf hw

end BMSZ.Theory.LeviExtension.Effective
