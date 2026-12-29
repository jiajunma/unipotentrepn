import CombUnipotent.Howe.VacuumLevels

/-!
# The associated graded comparison of JAMS Lemma 8.4 on the vacuum space

The same surjection on the polynomial side followed by the graded
isomorphism has the required formula on pure terms of both parities.
This formula determines it uniquely.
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

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {Z : Model s t α β b} {ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ Y} {v : Y}
  {e : Pol ι ≃ₗ[ℂ] vacuumSpace ρ v} (he : Z.VacuumMap ρ v e)

namespace VacuumMap

def Weighted : Prop :=
  Sheet s → ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X)
    (F : Layers V X) (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u)),
    let B := he.imageLayers M ha
    B.space = level F ((Z.vacuumClass e M).comp e.toLinearMap) ∧
    (∀ u, B.act u = he.D M (HC.direction P u)) ∧
    ∃ hT : Good B (he.K M),
      ∃! f : Theta (Poly V) (Poly W) a hF.graded →ₗ[Poly W] B.Gr,
        Function.Surjective f ∧
        (∀ h z, f (b.action hF.graded h z) = hT.graded h (f z)) ∧
        ∀ d m (p : Slot ι d) (x : F.space m),
          f ((diagonal (Poly V) (Poly W) a hF.graded).mkQ (p.val ⊗ₜ[Poly V] F.term m x)) =
            B.term (d/2+m) (he.imageTerm M ha p x)

theorem weighted : he.Weighted := by
  intro hs X _ _ M F hF ha
  let A := Z.presentation M ha
  let B := A.raising Z.onto Z.tgt
  let f := A.comparison Z.onto Z.src Z.tgt Z.actions hF
  obtain ⟨hT,hf,hk,hp⟩ := Z.lift_good M hs hF ha
  let T := he.gradeEquiv M ha
  let g := T.toLinearMap.comp f
  have eq (d m) (p : Slot ι d) (x : F.space m) :
      g ((diagonal (Poly V) (Poly W) a hF.graded).mkQ (p.val ⊗ₜ[Poly V] F.term m x)) =
        (he.imageLayers M ha).term (d/2+m) (he.imageTerm M ha p x) :=
    (congrArg T (hp d m p x)).trans (he.gradeEquiv_term M ha p x)
  refine ⟨he.image_space M ha,he.image_action M ha,hT.move (he.quotient M),g,
    ⟨T.surjective.comp hf,?_,eq⟩,?_⟩
  · intro h z
    exact (congrArg T (hk h z)).trans
      (gradedTransport_equivariant B.layers (he.quotient M) hT h (f z))
  rintro u ⟨_,_,hu⟩
  exact theta_ext (F := F) fun d m p x ↦ (hu d m p x).trans (eq d m p x).symm

end VacuumMap
end BMSZ.AC.Model
