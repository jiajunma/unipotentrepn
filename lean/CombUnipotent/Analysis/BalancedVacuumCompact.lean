import CombUnipotent.Analysis.BalancedVacuumPaths

/-!
# Compact generators of a Howe pair

The matrix in the Weyl formula is the infinitesimal action
f ↦ Y f − f X on the annihilation polarization. The two contributions have
opposite determinant conventions. When both gradings are balanced their
sum has zero trace.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Oscillator
open Vacuum
open LinearMap (trace toMatrix)

variable {l : ℕ} {G : Type*} [Group G] [TopologicalSpace G] (A : Oscillator G l)

theorem generated_dense {U : Subgroup G} {s : Set G}
    (hs : (U : Set G) ⊆ closure (Subgroup.closure s : Set G))
    (h : ∀ g ∈ s, ∃ p M, A.Generator p M ∧ M.trace = 0 ∧ g = p 1) :
    ∀ k : U, (A.atPoint k).op (vector l) = vector l := by
  have hcl : IsClosed (A.stabilizer : Set G) :=
    isClosed_eq (A.strong (vector l)) continuous_const
  have hsub : (Subgroup.closure s : Set G) ⊆ A.stabilizer :=
    fun g hg ↦ A.generated le_rfl h ⟨g,hg⟩
  exact fun k ↦ closure_minimal hsub hcl (hs k.property)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  (hd : C.IsHoweDual D) (b : Module.Basis (Fin l) ℂ (C.polarization D))

/-- Matrix on the −i eigenspace of L on Hom. -/
def compactMatrix (X : C.k) (Y : D.k) : Matrix (Fin l) (Fin l) ℂ :=
  toMatrix b b (C.targetAction D hd X + C.sourceAction D hd Y)

/-- Specifying the derived representation on an algebraically or
topologically generating family. The group may itself be a product. -/
structure CompactGenerators (A : Oscillator G l) (U : Subgroup G)
    (hd : C.IsHoweDual D) where
  basis : Module.Basis (Fin l) ℂ (C.polarization D)
  generators : Set G
  dense : (U : Set G) ⊆ closure (Subgroup.closure generators : Set G)
  derivative : ∀ g ∈ generators, ∃ p X Y,
    A.Generator p (compactMatrix hd basis X Y) ∧ g = p 1

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem compact_trace (X : C.k) (Y : D.k) :
    (compactMatrix hd b X Y).trace =
      ((D.gradingSignature.1 : ℂ) - D.gradingSignature.2) * trace ℂ _ (C.positiveAction X) +
        ((C.gradingSignature.2 : ℂ) - C.gradingSignature.1) * trace ℂ _ (D.positiveAction Y) := by
  rw [compactMatrix, ← LinearMap.trace_eq_matrix_trace ℂ b, map_add,
    C.trace_targetAction D hd, C.trace_sourceAction D hd]

theorem compact_vacuum (X : C.k) (Y : D.k) :
    weyl (compactMatrix hd b X Y) (vector l) =
      (-((D.gradingSignature.1 : ℂ) - D.gradingSignature.2) / 2 *
        trace ℂ _ (C.positiveAction X) + ((C.gradingSignature.1 : ℂ) - C.gradingSignature.2) / 2 *
          trace ℂ _ (D.positiveAction Y)) • vector l := by
  rw [weyl_vacuum, compact_trace]
  congr 1
  ring

variable {A hd} {U : Subgroup G}

theorem CompactGenerators.fixed (T : A.CompactGenerators U hd)
    (hC : C.gradingSignature.1 = C.gradingSignature.2)
    (hD : D.gradingSignature.1 = D.gradingSignature.2) :
    ∀ k : U, (A.atPoint k).op (vector l) = vector l := by
  apply A.generated_dense T.dense
  intro g hg
  obtain ⟨p,X,Y,hp,he⟩ := T.derivative g hg
  refine ⟨p,_,hp,?_,he⟩
  rw [compact_trace, hC, hD, sub_self, sub_self, zero_mul, zero_mul, zero_add]

open BMSZ.ClassicalSpace in
theorem quaternionic_dual (p q n : ℕ) :
    (quaternionicSymplectic p q).IsHoweDual (quaternionicOrthogonal n) :=
  ⟨(neg_neg (1 : ℂ)).symm, rfl⟩

open BMSZ.ClassicalSpace in
theorem quaternionic_balanced (p n : ℕ) :
    (quaternionicSymplectic p p).gradingSignature.1 =
      (quaternionicSymplectic p p).gradingSignature.2 ∧
    (quaternionicOrthogonal n).gradingSignature.1 =
      (quaternionicOrthogonal n).gradingSignature.2 := by
  rw [quaternionicSymplectic_signature, quaternionicOrthogonal_signature]
  exact ⟨rfl,rfl⟩

end BMSZ.Analysis.Heisenberg.Oscillator
