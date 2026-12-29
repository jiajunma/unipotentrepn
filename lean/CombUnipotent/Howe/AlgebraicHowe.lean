import CombUnipotent.Howe.AlgebraicHarmonics
import CombUnipotent.Howe.AlgebraicTransport
import CombUnipotent.Howe.AlgebraicHead

/-!
# Algebraic Howe correspondence for the real polynomial pair

The source is the module in the tensor product defining the full
coinvariants. A simple quotient on the target side corresponds to
a nonzero joint map with precisely this source convention.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)

include hs ht

theorem algebraic_howe : Z.AlgebraicHowe :=
  Z.howe_of_columns (Z.columns_of_harmonics hs ht (Z.algebraic_harmonics hs ht))

theorem algebraic_head (M : HC s X) (hm : M.Irreducible)
    (T : HC t (Z.Full M)) (hr : Z.Realizes M T) :
    Subsingleton (Z.Full M) ∨
      ∃! U : T.Parts, U.val ≠ ⊤ ∧ (HC.quotient U.prop).Irreducible ∧
        ∀ L : T.Parts, L.val ≠ ⊤ → L ≤ U :=
  Z.algebraic_head_of_howe (Z.algebraic_howe hs ht) hs.sheets hm hr

theorem algebraic_correspondence
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (M : HC s X) (hm : M.Irreducible) :
    ∃! T : HC t (Z.Full M), Z.Realizes M T ∧
      (Subsingleton (Z.Full M) ∨
        ∃! U : T.Parts, U.val ≠ ⊤ ∧ (HC.quotient U.prop).Irreducible ∧
          ∀ L : T.Parts, L.val ≠ ⊤ → L ≤ U) ∧
      ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (N : HC t Y), N.Irreducible →
        ((∃ f : Z.AlgebraicJoint M N, f ≠ 0) ↔
          ∃ q : Z.Full M →ₗ[ℂ] Y, T.Respects N q ∧ Function.Surjective q) := by
  obtain ⟨T,hr,he⟩ := Z.realization ht hv X M
  exact ⟨T,⟨hr,Z.algebraic_head hs ht M hm T hr,
    fun _ _ _ N hn ↦ Z.simple_quotient_iff M hr N hn⟩,fun _ h ↦ he _ h.1⟩

end BMSZ.AC.Model
