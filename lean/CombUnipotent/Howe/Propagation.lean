import CombUnipotent.Howe.Corrections
import CombUnipotent.Howe.Triangular

/-!
# Propagation to higher output degrees

Fix a vector of the input grade. If all its compact intertwiner values
in smaller output grades lie in a closed subspace stable under the
opposite group, the same holds for each raised term. The triangular
formula gives the conclusion for the whole space of intertwiners when
the output degree exceeds the input degree.
-/

noncomputable section
namespace BMSZ.Howe.Split.Symmetry
open Module

variable {E M K L : Type} [AddCommGroup E] [Module ℂ E]
  {P : Split E} {H : ClassicalSpace E} {G : Set (End ℂ E)}
  {s : P.Symmetry H G} {i j d : ℕ}

theorem Intertwines.comp {F : P.Grade i →ₗ[ℂ] P.Grade d} {T : P.Grade d →ₗ[ℂ] P.Grade j}
    (ht : s.Intertwines T) (hf : s.Intertwines F) : s.Intertwines (T.comp F) := by
  intro g hg x
  rw [LinearMap.comp_apply, hf, ht]
  rfl

variable [Group L] [AddCommGroup M] [Module ℂ M]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  {σ : L →* (M →L[ℂ] M)} {D : ℕ → Submodule ℂ M}
  {Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n}
  {Z : Submodule ℂ M} (hZ : IsClosed (Z : Set M)) (hz : InvariantUnder σ Z)

include hZ hz in
theorem Corrects.raised_mem (a : s.Corrects Y σ) (x : P.Grade i)
    (ih : ∀ n < j, ∀ F : P.Grade i →ₗ[ℂ] P.Grade n, s.Intertwines F → (Y n (F x)).val ∈ Z)
    (T : P.Grade i →ₗ[ℂ] P.Grade j) (ht : T ∈ s.raisedSpan i j) : (Y j (T x)).val ∈ Z := by
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨d, rfl, q, hq, F, hf, he⟩ := ht
    obtain ⟨U, hu, B, hb, ha⟩ := a q hq d
    have h := hu Z hZ hz _ (ih d (by omega) F hf)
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

variable [Group K] {π : K →* (M →L[ℂ] M)} {h : ∀ n, InvariantUnder π (D n)}

theorem Models.realize (a : s.Models h Y) {F : P.Grade i →ₗ[ℂ] P.Grade j}
    (hf : s.Intertwines F) : (h i).Maps (h j) ((Y i).arrowCongr (Y j) F) :=
  (a i j F).mpr hf

theorem Models.lift (a : s.Models h Y) {T : D i →ₗ[ℂ] D j} (ht : (h i).Maps (h j) T) :
    ∃ F : P.Grade i →ₗ[ℂ] P.Grade j, s.Intertwines F ∧ ∀ x, Y j (F x) = T (Y i x) := by
  obtain ⟨F, rfl⟩ := ((Y i).arrowCongr (Y j)).surjective T
  exact ⟨F, (a i j F).mp ht, fun x ↦ by
    rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]⟩

include hZ hz in
theorem Models.propagate [FiniteDimensional ℂ E] (a : s.Models h Y) (b : s.Corrects Y σ)
    (hg : QuadraticInvariants G) (hij : i < j) (v : D i)
    (ih : ∀ n < j, ∀ F : D i →ₗ[ℂ] D n, (h i).Maps (h n) F → (F v).val ∈ Z)
    (T : D i →ₗ[ℂ] D j) (ht : (h i).Maps (h j) T) : (T v).val ∈ Z := by
  obtain ⟨F, hf, he⟩ := a.lift ht
  obtain ⟨x, rfl⟩ := (Y i).surjective v
  rw [← he]
  refine b.raised_mem hZ hz x ?_ F (triangular_raise s hg hij F hf)
  intro n hn R hr
  have p := ih n hn _ (a.realize hr)
  rwa [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply] at p

end BMSZ.Howe.Split.Symmetry
