import CombUnipotent.Howe.Intertwiner
import CombUnipotent.Howe.KernelCovariance

/-!
# Transport of intertwiners between two homogeneous grades

The vacuum character is the same in every grade. It cancels even for
the covering groups, without a choice of splitting or of a square root.
-/

noncomputable section
namespace BMSZ.Howe
open Module

variable {K E M : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  {π : K →* (M →L[ℂ] M)}

namespace InvariantUnder

variable {A B C : Submodule ℂ M} (a : InvariantUnder π A) (b : InvariantUnder π B)

def Maps (T : A →ₗ[ℂ] B) : Prop :=
  ∀ k x, T (a.act k x) = b.act k (T x)

variable {a b} {c : InvariantUnder π C}

theorem Maps.comp {T : A →ₗ[ℂ] B} {U : B →ₗ[ℂ] C} (hu : b.Maps c U) (ht : a.Maps b T) :
    a.Maps c (U.comp T) := fun k x ↦ by rw [LinearMap.comp_apply, ht, hu]; rfl

theorem Maps.coe {T : A →ₗ[ℂ] B} (ht : a.Maps b T) :
    a.Equivariant (B.subtype.comp T) :=
  fun k x ↦ congrArg Subtype.val (ht k x)

theorem Equivariant.restrict {T : A →ₗ[ℂ] M} (ht : a.Equivariant T)
    (b : InvariantUnder π B) (h : ∀ x, T x ∈ B) :
    a.Maps b (T.codRestrict B h) :=
  fun k x ↦ Subtype.ext (ht k x)

end InvariantUnder

theorem character_ne_zero (χ : K →* ℂ) (k : K) : χ k ≠ 0 :=
  ((Group.isUnit k).map χ).ne_zero

namespace Split.Symmetry

variable {P : Split E} {H : ClassicalSpace E} {G : Set (End ℂ E)}
  (s : P.Symmetry H G) {D : ℕ → Submodule ℂ M} (h : ∀ d, InvariantUnder π (D d))
  (Y : ∀ d, P.Grade d ≃ₗ[ℂ] D d)

def Models : Prop :=
  ∀ i j (F : P.Grade i →ₗ[ℂ] P.Grade j),
    (h i).Maps (h j) ((Y i).arrowCongr (Y j) F) ↔ s.Intertwines F

theorem models_of_twist (χ : K →* ℂ) (κ : K → End ℂ E) (hr : Set.range κ = G)
    (he : ∀ k d x, π k (Y d x) =
      χ k • (Y d (s.pull (κ k) (hr ▸ Set.mem_range_self k) d x)).val) :
    s.Models h Y := by
  have hm (k d x) : (h d).act k (Y d x) =
      χ k • Y d (s.pull (κ k) (hr ▸ Set.mem_range_self k) d x) := Subtype.ext (he k d x)
  intro i j F
  let T := (Y i).arrowCongr (Y j) F
  have ht (x) : T (Y i x) = Y j (F x) := by
    dsimp only [T]
    rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
  change (h i).Maps (h j) T ↔ _
  constructor
  · intro hT g hg x
    obtain ⟨k, rfl⟩ := (show g ∈ Set.range κ from hr.symm ▸ hg)
    have e := hT k (Y i x)
    rw [hm, map_smul, ht, ht, hm] at e
    exact (Y j).injective (smul_right_injective _ (character_ne_zero χ k) e)
  intro hf k z
  obtain ⟨x, rfl⟩ := (Y i).surjective z
  rw [hm, map_smul, ht, ht, hm, hf]

end Split.Symmetry
end BMSZ.Howe
