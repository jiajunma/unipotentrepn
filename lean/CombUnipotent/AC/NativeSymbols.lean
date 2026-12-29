import CombUnipotent.Howe.VacuumModel
import CombUnipotent.AC.MoveHC

/-! # The graded map on the oscillator, written on native classes -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  (e : Pol ι ≃ₗ[ℂ] vacuumPart P)
  {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X)

variable [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)]
  [IsScalarTower ℂ (Poly A.V) (Pol ι)] [IsScalarTower ℂ (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) ℂ (Pol ι)]

namespace Native

/-- The actual target action is fixed first. A homogeneous term is
specified by its value in the quotient, even in a zero graded piece. -/
def Graded (b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (T : HC (ClassicalLift.target S A) Y)
    (q : vacuumPart P →ₗ[ℂ] X →ₗ[ℂ] Y) (F : HC.Filtration M) : Prop :=
  ∃ L : Layers S.V Y,
    L.space = level F.levels (q.comp e.toLinearMap) ∧
    (∀ u, L.act u = T.D (HC.direction S.space u)) ∧
    ∃ hT : Good L T.K,
      ∃ f : Theta (Poly A.V) (Poly S.V) a F.good.graded →ₗ[Poly S.V] L.Gr,
        Function.Surjective f ∧
        (∀ h z, f (b.action F.good.graded h z) = hT.graded h (f z)) ∧
        ∀ d m (p : Slot ι d) (x : F.levels.space m),
          ∃ y : L.space (d/2+m), y.val = q (e p.val) x.val ∧
            f ((diagonal (Poly A.V) (Poly S.V) a F.good.graded).mkQ
              (p.val ⊗ₜ[Poly A.V] F.levels.term m x)) = L.term (d/2+m) y

/-- The unfiltered action and the comparison with the full polynomial
quotient are independent of the input filtration. -/
def Action (R : Submodule ℂ (vacuumPart P ⊗[ℂ] X))
    (T : HC (ClassicalLift.target S A) ((vacuumPart P ⊗[ℂ] X) ⧸ R)) : Prop :=
  let q := (TensorProduct.mk ℂ (vacuumPart P) X).compr₂ R.mkQ
  T.FiniteLength ∧
  (∃ (T₀ : HC (ClassicalLift.target S A) (Z.Full M))
     (E : Z.Full M ≃ₗ[ℂ] ((vacuumPart P ⊗[ℂ] X) ⧸ R)),
    Z.Realizes M T₀ ∧ HC.Respects T₀ T E.toLinearMap ∧
    ∀ p x, E (Z.q M p x) = q (e p) x) ∧
  (∀ k : S.native.K, ∀ u : vacuumPart P, ∃ v : vacuumPart P,
    v.val = (P.ω.atPoint (k.val,1)).op u.val ∧
    ∀ x, T.K (ClassicalLift.compactLift P.target.standard.line k) (q u x) = q v x) ∧
  (∀ (B : S.space.g) u x, T.D B (q u x) = q (Z.vacuumTargetLie B u) x) ∧
  (∀ F : HC.Filtration M, Graded P e M b T q F) ∧
  ∃ F : HC.Filtration M, Graded P e M b T q F

/-- Existence on the specified quotient before an orbit is chosen. -/
def Result (R : Submodule ℂ (vacuumPart P ⊗[ℂ] X)) : Prop :=
  ∃ T : HC (ClassicalLift.target S A) ((vacuumPart P ⊗[ℂ] X) ⧸ R), Action P Z e M R T

end Native

variable {P Z e} (h : Z.VacuumMap (Fock.Schrodinger.op P.model.basis)
  (Analysis.Vacuum.vector P.dim) e)

set_option maxHeartbeats 800000 in
include h in
theorem Model.VacuumMap.graded_native
    (hs : ClassicalCover (ClassicalLift.source S A))
    (T : HC (ClassicalLift.target S A) (Z.VacuumFull e M))
    (hk : (fun g ↦ T.K g) = h.K M) (hd : ∀ B, T.D B = h.D M B)
    (F : HC.Filtration M) :
    Native.Graded P e M b T (Z.vacuumClass e M) F := by
  obtain ⟨hs',hd',hT,⟨f,⟨hf,he,hp⟩,_⟩⟩ :=
    h.weighted hs.sheets X M F.levels F.good F.agrees
  refine ⟨h.imageLayers M F.agrees,hs',fun u ↦ (hd' u).trans (hd _).symm,?_⟩
  rw [show ⇑T.K = h.K M from hk]
  exact ⟨hT,f,hf,he,fun d m p x ↦ ⟨h.imageTerm M F.agrees p x,rfl,hp d m p x⟩⟩

end BMSZ.AC
