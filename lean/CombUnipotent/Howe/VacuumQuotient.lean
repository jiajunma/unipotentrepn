import CombUnipotent.Howe.VacuumRelations

/-!
# Full algebraic coinvariants on the Heisenberg-generated space

The Lie action in this construction is obtained by quantizing on
the ambient Heisenberg module, then restricting to its vacuum space.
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

variable (Z : Model s t α β b)
  {ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ Y} {v : Y}
  (e : Pol ι ≃ₗ[ℂ] vacuumSpace ρ v) (M : HC s X)

def vacuumSourceLie (A : Q.g) : Module.End ℂ (vacuumSpace ρ v) :=
  vacuumOperator ρ v (P.howeSpace Q Z.chart.dual) (Fock.lie 0 A.val)

def vacuumTargetLie (B : P.g) : Module.End ℂ (vacuumSpace ρ v) :=
  vacuumOperator ρ v (P.howeSpace Q Z.chart.dual) (Fock.lie B.val 0)

def vacuumRelations :=
  tensorRelations M (transferAction e Z.polynomialSource) (Z.vacuumSourceLie (ρ := ρ) (v := v))

abbrev VacuumFull := (vacuumSpace ρ v ⊗[ℂ] X) ⧸ Z.vacuumRelations e M

def vacuumClass : vacuumSpace ρ v →ₗ[ℂ] X →ₗ[ℂ] Z.VacuumFull e M :=
  (TensorProduct.mk ℂ (vacuumSpace ρ v) X).compr₂ (Z.vacuumRelations e M).mkQ

variable {Z e} (he : Z.VacuumMap ρ v e)

include he in
theorem VacuumMap.relations :
    (Z.relations M).map (TensorProduct.congr e (LinearEquiv.refl ℂ X)).toLinearMap =
      Z.vacuumRelations e M :=
  Z.transport_relations M _ _ e (fun g p ↦ (transfer_apply e Z.polynomialSource g p).symm)
    (fun A ↦ he.derived 0 A.val)

include he in
def VacuumMap.quotient : Z.Full M ≃ₗ[ℂ] Z.VacuumFull e M :=
  Submodule.Quotient.equiv _ _ _ (he.relations M)

theorem VacuumMap.quotient_apply (p : Pol ι) (x : X) :
    he.quotient M (Z.q M p x) = Z.vacuumClass e M (e p) x := rfl

def VacuumMap.K (h : H) : Module.End ℂ (Z.VacuumFull e M) :=
  (he.quotient M).conj (Z.K M h)

def VacuumMap.D (B : P.g) : Module.End ℂ (Z.VacuumFull e M) :=
  (he.quotient M).conj (Z.D M B)

theorem VacuumMap.K_class (h : H) (u : vacuumSpace ρ v) (x : X) :
    he.K M h (Z.vacuumClass e M u x) =
      Z.vacuumClass e M (transferAction e Z.polynomialCompact h u) x := by
  obtain ⟨p,rfl⟩ := e.surjective u
  rw [transfer_apply,← he.quotient_apply,VacuumMap.K,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

theorem VacuumMap.D_class (A : P.g) (u : vacuumSpace ρ v) (x : X) :
    he.D M A (Z.vacuumClass e M u x) =
      Z.vacuumClass e M (Z.vacuumTargetLie A u) x := by
  obtain ⟨p,rfl⟩ := e.surjective u
  have h : Z.vacuumTargetLie A (e p) = e (Z.omegaLeft A p) := (he.derived A.val 0 p).symm
  rw [h,← he.quotient_apply,VacuumMap.D,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

end BMSZ.AC.Model
