import CombUnipotent.Howe.LowerTerms
import CombUnipotent.Analysis.StarGenerationTransfer

/-!
# From a leading symbol to an identity in Schwartz space

The error is a finite sum of compact intertwiners into strictly
smaller output grades. The full operator preserves every closed
invariant subspace for the opposite member of the pair.
-/

noncomputable section
namespace BMSZ.Howe
open Module MvPolynomial Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Fock

variable {ι E M K L : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [Group K] [Group L] {P : Split E} {β : (ι → ℂ) →ₗ[ℂ] E}
  {D : ℕ → Submodule ℂ M} {φ : Pol ι →ₗ[ℂ] M}
  {H : ClassicalSpace E} {G : Set (End ℂ E)} {π : K →* (M →L[ℂ] M)}
  {σ : L →* (M →L[ℂ] M)}

def PreservesClosed (σ : L →* (M →L[ℂ] M)) (U : End ℂ M) : Prop :=
  ∀ Z : Submodule ℂ M, IsClosed (Z : Set M) → InvariantUnder σ Z →
    ∀ x ∈ Z, U x ∈ Z

theorem preserves_act [PolynormableSpace ℂ M] {V I : Type} [Fintype I]
    [AddCommGroup V] [Module ℂ V] {t : Paths V L I}
    (A : Differential t σ) (v : Coordinate V) : PreservesClosed σ (A.act v) := by
  intro Z hc hz x hx
  rw [Differential.act_apply]
  exact Z.sum_mem fun i _ ↦ Z.smul_mem _ (A.stable hc hz i x hx)

def Split.Symmetry.Corrects (s : P.Symmetry H G)
    (Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n) (σ : L →* (M →L[ℂ] M)) : Prop :=
  ∀ q ∈ invariant G 2, ∀ d, ∃ U : End ℂ M, PreservesClosed σ U ∧
    ∃ B : ∀ n, P.Grade d →ₗ[ℂ] P.Grade n, (∀ n, s.Intertwines (B n)) ∧
    ∀ x : P.Grade d, ∀ y : P.Grade (d+2), y.val = (q ∘ P.neg) * x.val →
      U (Y d x) = (Y (d+2) y).val +
        ∑ n ∈ Finset.range (d+1), (Y n (B n x)).val

namespace Coordinates

variable [Fintype ι] (c : Coordinates P β) (hi : Function.Injective φ)
  (hD : ∀ n, (Slot ι n).map φ = D n)

theorem compare_top {q : E → ℂ} {r : Pol ι} (hr : ∀ z, eval z r = q (β z))
    (d : ℕ) (p : Slot ι d) (t : Slot ι (d+2))
    (h : (c.slotEquiv (d+2) t).val = (q ∘ P.neg) * (c.slotEquiv d p).val) :
    t.val = r * p.val := by
  have he : c.evaluate r = q ∘ P.neg := by
    funext x
    change eval (c.read x) r = q (P.neg x)
    rw [hr, c.project]
  apply c.injective
  rw [c.evaluate_mul, he]
  exact h

omit [TopologicalSpace M] [IsTopologicalAddGroup M] in
theorem corrections {q : E → ℂ} {A : End ℂ (Pol ι)} {U : End ℂ M}
    (ha : Leading β A q) (hu : ∀ p, U (φ p) = φ (A p))
    (d : ℕ) (x : P.Grade d) (y : P.Grade (d+2)) (h : y.val = (q ∘ P.neg) * x.val) :
    U (c.realization hi hD d x) = (c.realization hi hD (d+2) y).val +
      ∑ n ∈ Finset.range (d+1), (c.realization hi hD n (c.component A d n x)).val := by
  obtain ⟨r, _, hr, hdeg⟩ := ha
  obtain ⟨p, rfl⟩ := (c.slotEquiv d).surjective x
  obtain ⟨t, rfl⟩ := (c.slotEquiv (d+2)).surjective y
  have hp : (A p.val - t.val).totalDegree ≤ d := by
    rw [c.compare_top hr d p t h]
    exact hdeg d p
  simp only [c.component_slot, c.realize_slot, hu]
  simpa only [map_add, map_sum] using congrArg φ (subtract_top t.prop hp)

include c hi hD in
theorem corrects [TopologicalSpace K] (s : P.Symmetry H G) (a : CompactMotion β φ G π)
    (hop : ∀ q ∈ invariant G 2, ∃ (A : End ℂ (Pol ι)) (U : End ℂ M), Leading β A q ∧
      PreservesClosed σ U ∧ (∀ p, U (φ p) = φ (A p)) ∧ (∀ k x, π k (U x) = U (π k x))) :
    s.Corrects (c.realization hi hD) σ := by
  intro q hq d
  obtain ⟨A, U, ha, hs, he, hk⟩ := hop q hq
  exact ⟨U, hs, c.component A d, c.component_intertwines s a (a.commute hi he hk) d,
    c.corrections hi hD ha he d⟩

end Coordinates
end BMSZ.Howe
