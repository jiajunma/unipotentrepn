import CombUnipotent.AC.StableSource
import CombUnipotent.Howe.CoreDimension
import CombUnipotent.Howe.VacuumSpace
import CombUnipotent.Howe.WeylCodomain

/-! # Restriction of the entire normalized Weyl algebra to the Gaussian module -/

noncomputable section
namespace BMSZ.AC.IdealTransfer
open Module Howe Analysis.SectionTen.Moment Fock ClassicalSpace
open UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {C : ClassicalSpace E} {ρ : E →ₗ[ℂ] End ℂ X} (h : Quantization.CCR C ρ) (v : X)

theorem preserves_vacuum (a : End ℂ X) (ha : a ∈ (weyl h).algebra) :
    ∀ x ∈ vacuumSpace ρ v, a x ∈ vacuumSpace ρ v := by
  change a ∈ Algebra.adjoin ℂ (Set.range (weyl h).gen) at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨z,rfl⟩ := ha
    intro x hx
    rw [weyl_gen,LinearMap.smul_apply]
    exact (vacuumSpace ρ v).smul_mem _ (vacuum_stable ρ v z x hx)
  | algebraMap c =>
    intro x hx
    exact (vacuumSpace ρ v).smul_mem c hx
  | add _ _ _ _ ha hb =>
    intro x hx
    exact (vacuumSpace ρ v).add_mem (ha x hx) (hb x hx)
  | mul _ _ _ _ ha hb =>
    intro x hx
    exact ha _ (hb x hx)

/-- Act before passing to tensor coinvariants. Only the two commuting
enveloping images enter the relations on the quotient. -/
def vacuumAction : (weyl h).algebra →ₐ[ℂ] End ℂ (vacuumSpace ρ v) where
  toFun a := a.val.restrict (preserves_vacuum h v a.val a.prop)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem vacuum_operator [FiniteDimensional ℂ E] (U : End ℂ E) :
    vacuumAction h v (operatorIn h U) = vacuumOperator ρ v C U := rfl

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {σ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (hs : Quantization.CCR (P.howeSpace Q hd) σ) [Nontrivial X]

theorem vacuum_target (u : matrixLie P) :
    vacuumAction hs v (targetIn hd hs (ι ℂ u)) =
      vacuumOperator σ v (P.howeSpace Q hd) (Fock.lie u.val 0) := by
  rw [targetIn_gen,vacuum_operator]

theorem vacuum_source (u : matrixLie Q) :
    vacuumAction hs v (sourceIn hd hs (ι ℂ u)) =
      vacuumOperator σ v (P.howeSpace Q hd) (Fock.lie 0 u.val) := by
  rw [sourceIn_gen,vacuum_operator]

end BMSZ.AC.IdealTransfer
