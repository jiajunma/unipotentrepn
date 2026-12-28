import CombUnipotent.Theory.ParabolicTraceDensity
import CombUnipotent.Theory.MixedParameterAtLevi

/-! # Using the given smooth induction model in the parabolic character integral -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open InducedUnitary SmoothInduction
namespace Factors
variable {d : Factors p}
variable {H : Type} [Group H] {A : Decomposition d.P d.dk} {X : Action M} {Z : Action H}
  {Y : Action G} {S : Sections A Z Y}

/-- The fibre of a section model may be given on a covering product.
Only its action has to descend. -/
structure Identifies (d : Factors p) (X : Action M) {A : Decomposition d.P d.dk}
    (S : Sections A Z Y) where
  e : Z.V ≃L[ℂ] X.V
  modulus : ∀ m n, A.δ (d.pair (m,n)) = p.modulus m
  action : ∀ m n x, e (Z.act (S.levi (d.pair (m,n))) x) = X.act m (e x)

namespace Identifies
variable (h : Identifies d X S)

def eval (g : G) := h.e.toContinuousLinearMap.comp (SmoothInduction.value S g)

theorem eval_apply (g : G) (y : Y.V) : h.eval g y = h.e (S.realize y g) := rfl

variable [IsTopologicalGroup M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem transport (a : d.P) (x : Z.V) :
    h.e (weight S a x) = d.rho X a (h.e x) := by
  have hs : Function.Surjective d.pair := d.unique.2
  obtain ⟨⟨m,n⟩,rfl⟩ := hs a
  change h.e ((Real.sqrt (A.δ _) : ℂ) • Z.act (S.levi _) x) = _
  rw [map_smul,h.modulus,h.action,d.rho_pair]

theorem pull_section {φ : G → X.V}
    (hφ : ∀ (a : d.P) g, φ (a.val * g) = d.rho X a (φ g)) :
    Covariant S (h.e.symm ∘ φ) := by
  intro a g
  change h.e.symm (φ _) = weight S a (h.e.symm (φ g))
  apply h.e.injective
  rw [h.transport,h.e.apply_symm_apply,h.e.apply_symm_apply,hφ]

end Identifies
end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
