import CombUnipotent.Howe.Bidegree

/-!
# Extraction of the input degree

Dilation of the first phase by two has distinct eigenvalues in all
nonnegative degrees. Terms of a given input degree can therefore be
retained before expanding the coefficients of any homogeneous kernel.
-/

noncomputable section
namespace BMSZ.Howe.Split
open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (P : Split E)

def dilation : End ℂ (E → ℂ) where
  toFun f := fun x ↦ f ((2 : ℂ) • P.pos x + P.neg x)
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

def weight (i : ℕ) := P.dilation.eigenspace (2 ^ i)

theorem bigrade_weight (i j : ℕ) : P.bigrade i j ≤ P.weight i := by
  intro f hf
  apply End.mem_eigenspace_iff.mpr
  funext x
  change f ((2 : ℂ) • P.pos x + P.neg x) = 2 ^ i * f x
  simpa only [one_pow, mul_one, one_smul] using P.bigrade_scale hf 2 1 x

theorem weight_independent : iSupIndep P.weight := by
  have hi : Function.Injective (fun i : ℕ ↦ (2 : ℂ) ^ i) := by
    intro i j h
    apply Nat.pow_right_injective (show 2 ≤ (2 : ℕ) from le_rfl)
    change (2 : ℂ) ^ i = (2 : ℂ) ^ j at h
    change (2 : ℕ) ^ i = (2 : ℕ) ^ j
    exact_mod_cast h
  exact P.dilation.eigenspaces_iSupIndep.comp hi

def retain (S : Submodule ℂ (E → ℂ)) (i : ℕ) :=
  (S ⊓ P.weight i) ⊔ ⨆ k, ⨆ (_ : k ≠ i), P.weight k

theorem retain_mem {i a b : ℕ} {f : E → ℂ} {S : Submodule ℂ (E → ℂ)}
    (hf : f ∈ P.bigrade a b) (h : a = i → f ∈ S) : f ∈ P.retain S i := by
  by_cases he : a = i
  · subst a
    exact Submodule.mem_sup_left ⟨h rfl, P.bigrade_weight i b hf⟩
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a
    (Submodule.mem_iSup_of_mem he (P.bigrade_weight a b hf)))

theorem of_retain {i j : ℕ} {f : E → ℂ} {S : Submodule ℂ (E → ℂ)}
    (hf : f ∈ P.bigrade i j) (h : f ∈ P.retain S i) : f ∈ S := by
  have hw := P.bigrade_weight i j hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
  have h₁ : b ∈ P.weight i := (Submodule.add_mem_iff_right _ ha.2).mp hw
  have hz := Submodule.disjoint_def.mp (P.weight_independent i) b h₁ hb
  rw [hz, add_zero]
  exact ha.1

end BMSZ.Howe.Split
