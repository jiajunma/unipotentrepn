import CombUnipotent.LeviExtension.StableUnitEquivariant
import CombUnipotent.LeviExtension.StableUnitTranslate

/-! # The symbol-evaluated pointwise function is covariant -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule

/-- The symbol-evaluated pointwise function is covariant. -/
theorem stable_unit_evaluation
    (hx : Mixed.OnSlice hE.adapted.space N)
    (D : H → End ℂ N)
    (hl : H ≤ levi s E)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        D h ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • D h n)
    (l : Coordinate V)
    (f : G → N)
    (hf : ∀ g : G, ∀ h : H, f (g * h.val) = D h (f g)) :
    ∀ g : G, ∀ h : H,
      read l (unitSymbol hE s N (g * h.val)) • f (g * h.val) =
        D h (read l (unitSymbol hE s N g) • f g) := by
  intro g h
  obtain ⟨hc, hlin⟩ := stable_unit_translate hE hl g h l
  have hlin' :
      (l.comp (s.rep (g * h.val)).conj.toLinearMap).comp (middleLift hE) =
        (((l.comp (s.rep g).conj.toLinearMap).comp
          (s.rep h.val).conj.toLinearMap).comp (middleLift hE)) := by
    rw [hlin]
  have hstar : ∀ n : N,
      read l (unitSymbol hE s N (g * h.val)) • D h n =
        D h (read l (unitSymbol hE s N g) • n) := by
    intro n
    rw [unit_action hE hx l (g * h.val) (D h n),
      unit_action hE hx l g n, map_add, map_smul, hc,
      stable_unit_equivariant hE s D hl hgen h
        (l.comp (s.rep g).conj.toLinearMap) n, hlin']
  rw [hf g h]
  exact hstar (f g)

end BMSZ.Theory.LeviExtension.Effective
