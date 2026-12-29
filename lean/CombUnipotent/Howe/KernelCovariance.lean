import CombUnipotent.Howe.Kernel
import CombUnipotent.Howe.Components
import CombUnipotent.Howe.InvariantSymbols

/-!
# Equivariance of the coherent kernel correspondence

Substitution on scalar polynomials acts by pullback. The vacuum factor
will cancel from the two compact actions on an intertwiner. A kernel is
invariant exactly when its operator intertwines the pullbacks.
-/

noncomputable section
namespace BMSZ.Howe.Split
open Module
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {P : Split E}
  {H : ClassicalSpace E} {G : Set (End ℂ E)}

structure Symmetry (P : Split E) (H : ClassicalSpace E) (G : Set (End ℂ E)) : Prop where
  paired : P.Paired H
  stable : P.Stable G
  preserves : Preserves H G

variable (s : P.Symmetry H G)

def Symmetry.pull (g : End ℂ E) (hg : g ∈ G) (i : ℕ) : End ℂ (P.Grade i) where
  toFun f := ⟨f.val ∘ g, side_comp f.prop g (s.stable.2 g hg)⟩
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

variable {i j : ℕ}

def Symmetry.Intertwines (T : P.Grade i →ₗ[ℂ] P.Grade j) : Prop :=
  ∀ g : End ℂ E, ∀ hg : g ∈ G, ∀ f, T (s.pull g hg i f) = s.pull g hg j (T f)

theorem Symmetry.pull_vector (g : End ℂ E) (hg : g ∈ G) (i : ℕ) (x : E) :
    s.pull g hg i (P.vector H i (g x)) = P.vector H i x := by
  apply Subtype.ext
  funext y
  change H.B (P.neg (g y)) (P.pos (g x)) ^ i = H.B (P.neg y) (P.pos x) ^ i
  rw [s.stable.2 g hg, s.stable.1 g hg, (s.preserves g hg).2]

theorem Symmetry.Intertwines.fixed {T : P.Grade i →ₗ[ℂ] P.Grade j}
    (ht : s.Intertwines T) : P.kernel H i j T ∈ fixedFunctions G := by
  intro g hg x
  have he := ht g hg (P.vector H i (g x))
  rw [s.pull_vector] at he
  exact congrArg (fun f : P.Grade j ↦ f.val x) he.symm

variable [FiniteDimensional ℂ E]

theorem Symmetry.intertwines_iff (T : P.Grade i →ₗ[ℂ] P.Grade j) :
    s.Intertwines T ↔ P.kernel H i j T ∈ P.fixedGrade G i j := by
  refine ⟨fun h ↦ ⟨P.kernel_grade H T, h.fixed s⟩, fun h g hg ↦ ?_⟩
  suffices T.comp (s.pull g hg i) = (s.pull g hg j).comp T from
    fun f ↦ DFunLike.congr_fun this f
  apply LinearMap.ext_on_range (vector_span s.paired i)
  intro x
  obtain ⟨x, rfl⟩ := (s.preserves g hg).1 x
  rw [LinearMap.comp_apply, s.pull_vector, LinearMap.comp_apply]
  apply Subtype.ext
  funext y
  have e := h.2 g hg (P.pos x + P.neg y)
  rw [map_add, ← s.stable.1 g hg, ← s.stable.2 g hg, P.kernel_eval, P.kernel_eval] at e
  exact e.symm

theorem Symmetry.kernel_preimage {q : E → ℂ} (hq : q ∈ P.fixedGrade G i j) :
    ∃ T : P.Grade i →ₗ[ℂ] P.Grade j, s.Intertwines T ∧ P.kernel H i j T = q := by
  have h : q ∈ LinearMap.range (P.kernel H i j) := by
    rw [kernel_range s.paired]
    exact hq.1
  obtain ⟨T, rfl⟩ := h
  exact ⟨T, (s.intertwines_iff T).mpr hq, rfl⟩

end BMSZ.Howe.Split
