import CombUnipotent.Analytic.FamilyPrincipalOrbit
import CombUnipotent.Analytic.FamilyGeneration

/-! # The generating criterion and the principal witness in a product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_span_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (p x : FamilyAlgebra
    n) :
    x ∈ threeWeightSpan p ↔ ∀ i, x i ∈ threeWeightSpan (p i) := by
  constructor
  · intro hx i
    exact family_span_project i p hx
  · intro hx
    rw [← family_single_sum x]
    apply (threeWeightSpan p).toSubmodule.sum_mem
    intro i _
    exact family_span_supported i p (hx i)

theorem family_generation_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (p :
    FamilyAlgebra n) :
    PrincipalGenerators p ↔ ∀ i, PrincipalGenerators (p i) := by
  constructor
  · intro hp i
    exact family_generator_at i hp
  · intro hp
    change threeWeightSpan p = ⊤
    apply family_lie_span_full
    intro i v
    apply family_span_supported i p
    have hi : threeWeightSpan (p i) = ⊤ := hp i
    rw [hi]
    exact LieSubalgebra.mem_top v

theorem family_principal_generators {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    PrincipalGenerators (familyPrincipal n) := by
  change threeWeightSpan (familyPrincipal n) = ⊤
  apply family_lie_span_full
  intro i v
  apply family_span_supported i (familyPrincipal n)
  have hi : threeWeightSpan (familyPrincipal n i) = ⊤ :=
    matrix_principal_generators (n := n i)
  rw [hi]
  exact LieSubalgebra.mem_top v

theorem family_principal_witness {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    PrincipalWitness (familyPrincipal n) (familyRaising n) (familyLowering n) := by
  refine ⟨family_standard_triple n, ?_, family_standard_minimal n⟩
  apply family_lie_span_full
  intro i v
  apply family_span_supported i (familyPrincipal n)
  have hi : threeWeightSpan (familyPrincipal n i) = ⊤ :=
    matrix_principal_generators (n := n i)
  rw [hi]
  exact LieSubalgebra.mem_top v

theorem family_witness_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (p u v :
    FamilyAlgebra n) :
    PrincipalWitness p u v ↔ ∀ i, PrincipalWitness (p i) (u i) (v i) := by
  constructor
  · intro h i
    refine ⟨family_triple_at h.1 i, family_generator_at i h.2.1, ?_⟩
    exact (family_minimal_components (family_triple_components h.1).1).mp h.2.2 i
  · intro h
    refine ⟨family_triple_iff.mpr (fun i => (h i).1), ?_,
      family_minimal_of_components (fun i => (h i).2.2)⟩
    change threeWeightSpan p = ⊤
    apply family_lie_span_full
    intro i v
    apply family_span_supported i p
    have hi : threeWeightSpan (p i) = ⊤ := (h i).2.1
    rw [hi]
    exact LieSubalgebra.mem_top v

end BMSZ.Counting.Analytic
