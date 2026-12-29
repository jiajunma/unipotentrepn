import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeIsolate

/-! # Left multipliers of finite-dimensional matrix spans -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

abbrev Blocks (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :=
  ∀ i, Module.End ℂ (V i)

/-- The span need not contain the identity, but its left multipliers do. -/
def multiplier (M : Submodule ℂ (Blocks V)) : Subalgebra ℂ (Blocks V) where
  carrier := {a | ∀ b ∈ M, a*b ∈ M}
  zero_mem' := fun b _ ↦ by rw [zero_mul]; exact M.zero_mem
  one_mem' := fun b hb ↦ by rwa [one_mul]
  add_mem' := fun ha hc b hb ↦ by rw [add_mul]; exact M.add_mem (ha b hb) (hc b hb)
  mul_mem' := fun ha hc b hb ↦ by rw [mul_assoc]; exact ha _ (hc b hb)
  algebraMap_mem' c b hb := by rw [← Algebra.smul_def]; exact M.smul_mem c hb

variable (M : Submodule ℂ (Blocks V))

@[instance_reducible]
def coordinate (i : ι) : Module (multiplier M) (V i) :=
  Module.compHom (V i) ((Pi.evalRingHom _ i).comp (multiplier M).val.toRingHom)

theorem coordinate_action (i : ι) (a : multiplier M) (x : V i) :
    letI := coordinate M i
    a • x = a.val i x := rfl

theorem coordinate_tower (i : ι) :
    letI := coordinate M i
    IsScalarTower ℂ (multiplier M) (V i) := by
  let := coordinate M i
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Cyclicity of each nonzero vector is enough, without a prior choice
of an algebra structure on the span. -/
def Cyclic (M : Submodule ℂ (Blocks V)) : Prop :=
  ∀ i, ∀ x : V i, x ≠ 0 → ∀ y : V i, ∃ a : Blocks V, a ∈ M ∧ a i x = y

theorem coordinate_simple (h : Cyclic M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a*b ∈ M) (i : ι) [Nontrivial (V i)] :
    letI := coordinate M i
    IsSimpleModule (multiplier M) (V i) := by
  let := coordinate M i
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance,fun x hx y ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := h i x hx y
  exact ⟨⟨a,hm a ha⟩,he⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
