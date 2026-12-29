import CombUnipotent.Howe.Propagation

/-!
# Raising relative to a prescribed algebraic subspace

For each quadratic invariant use an operator preserving the given
subspace. This version of the triangular step needs no exponential
action on the polynomial module and no closure assumption.
-/

noncomputable section
namespace BMSZ.Howe.Split.Symmetry

open Module

variable {E M K : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
  {P : Split E} {H : ClassicalSpace E} {G : Set (End ℂ E)}
  {s : P.Symmetry H G} {i j d : ℕ} {D : ℕ → Submodule ℂ M}
  {Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n} {Z : Submodule ℂ M}

def Raises (s : P.Symmetry H G) (Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n)
    (Z : Submodule ℂ M) : Prop :=
  ∀ q ∈ invariant G 2, ∀ d, ∃ U : End ℂ M, (∀ x ∈ Z, U x ∈ Z) ∧
    ∃ B : ∀ n, P.Grade d →ₗ[ℂ] P.Grade n, (∀ n, s.Intertwines (B n)) ∧
    ∀ x : P.Grade d, ∀ y : P.Grade (d+2), y.val = (q ∘ P.neg) * x.val →
      U (Y d x) = (Y (d+2) y).val +
        ∑ n ∈ Finset.range (d+1), (Y n (B n x)).val

theorem Raises.raised_mem (a : s.Raises Y Z) (x : P.Grade i)
    (ih : ∀ n < j, ∀ F : P.Grade i →ₗ[ℂ] P.Grade n, s.Intertwines F → (Y n (F x)).val ∈ Z)
    (T : P.Grade i →ₗ[ℂ] P.Grade j) (ht : T ∈ s.raisedSpan i j) : (Y j (T x)).val ∈ Z := by
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨d, rfl, q, hq, F, hf, he⟩ := ht
    obtain ⟨U, hu, B, hb, ha⟩ := a q hq d
    have h := hu _ (ih d (by omega) F hf)
    rw [ha (F x) (T x) (he x)] at h
    refine (Z.add_mem_iff_left ?_).mp h
    refine Z.sum_mem fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    exact ih n (by omega) _ ((hb n).comp hf)
  | zero =>
    rw [LinearMap.zero_apply, map_zero]
    exact Z.zero_mem
  | add F T _ _ hf ht =>
    rw [LinearMap.add_apply, map_add]
    exact Z.add_mem hf ht
  | smul c F _ hf =>
    rw [LinearMap.smul_apply, map_smul]
    exact Z.smul_mem _ hf

variable [TopologicalSpace M] [IsTopologicalAddGroup M]
variable [Group K] {π : K →* (M →L[ℂ] M)} {h : ∀ n, InvariantUnder π (D n)}

theorem Models.raise_value [FiniteDimensional ℂ E] (a : s.Models h Y) (b : s.Raises Y Z)
    (hg : QuadraticInvariants G) (hij : i < j) (v : D i)
    (ih : ∀ n < j, ∀ F : D i →ₗ[ℂ] D n, (h i).Maps (h n) F → (F v).val ∈ Z)
    (T : D i →ₗ[ℂ] D j) (ht : (h i).Maps (h j) T) : (T v).val ∈ Z := by
  obtain ⟨F, hf, he⟩ := a.lift ht
  obtain ⟨x, rfl⟩ := (Y i).surjective v
  rw [← he]
  refine b.raised_mem x ?_ F (triangular_raise s hg hij F hf)
  intro n hn R hr
  have p := ih n hn _ (a.realize hr)
  rwa [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply] at p

end BMSZ.Howe.Split.Symmetry
