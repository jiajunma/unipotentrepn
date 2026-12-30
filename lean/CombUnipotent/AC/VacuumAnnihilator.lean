import CombUnipotent.AC.VacuumRestriction
import CombUnipotent.AC.TransferRelations
import CombUnipotent.AC.HCAnnihilator

/-! # The transferred ideal on tensor coinvariants and their equivariant images -/

noncomputable section
namespace BMSZ.AC.IdealTransfer
open Module Howe Analysis.SectionTen.Moment Fock ClassicalSpace ClassicalSpace.PolarOrbit
open UniversalEnvelopingAlgebra BMSZ.Counting.Continuation Symbols
open BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {X Y M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup M] [Module ℂ M]

/-- The pure classes span each linear tensor quotient, including the zero quotient. -/
theorem span_classes (R : Submodule ℂ (X ⊗[ℂ] M)) :
    Submodule.span ℂ (Set.range fun z : X × M ↦ R.mkQ (z.1 ⊗ₜ[ℂ] z.2)) = ⊤ := by
  refine eq_top_iff.mpr fun y hy ↦ ?_
  clear hy
  obtain ⟨z,rfl⟩ := R.mkQ_surjective y
  induction z using TensorProduct.inductionOn with
  | tmul p m => exact Submodule.subset_span ⟨(p,m),rfl⟩
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem intertwine_words {L : Type} [LieRing L] [LieAlgebra ℂ L]
    (a : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] End ℂ X)
    (b : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] End ℂ Y)
    (q : X →ₗ[ℂ] M →ₗ[ℂ] Y)
    (h : ∀ z : L, ∀ p m, b (ι ℂ z) (q p m) = q (a (ι ℂ z) p) m)
    (u : UniversalEnvelopingAlgebra ℂ L) : ∀ p m, b u (q p m) = q (a u p) m := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : L →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ L)) := by
    rw [AV.enveloping_generated]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hu =>
    obtain ⟨z,rfl⟩ := hu
    exact h z
  | algebraMap c =>
    intro p m
    rw [AlgHom.commutes,AlgHom.commutes]
    change c • q p m = q (c • p) m
    rw [map_smul,LinearMap.smul_apply]
  | add _ _ _ _ hu hv =>
    intro p m
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hu,hv,map_add,
      LinearMap.add_apply]
  | mul _ _ _ _ hu hv =>
    intro p m
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hv,hu]

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Group G] [Group H]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} {s : Cover G Q} {t : Cover H P}
  (hd : P.IsHoweDual Q) {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ) [Nontrivial X] (v : X)
  (N : HC s M) (T : HC t Y) (q : vacuumSpace ρ v →ₗ[ℂ] M →ₗ[ℂ] Y)

set_option maxHeartbeats 900000 in
theorem vacuum_ann
    (hspan : Submodule.span ℂ (Set.range fun z : vacuumSpace ρ v × M ↦ q z.1 z.2) = ⊤)
    (hsource : ∀ (z : Q.g) p m,
      q (vacuumOperator ρ v (P.howeSpace Q hd) (Fock.lie 0 z.val) p) m + q p (N.D z m) = 0)
    (htarget : ∀ (z : P.g) p m, T.D z (q p m) =
      q (vacuumOperator ρ v (P.howeSpace Q hd) (Fock.lie z.val 0) p) m) :
    transferred hd h (Isometry.core N.fibre.ann) ≤ T.fibre.ann := by
  have hJ : ∀ u ∈ Isometry.core N.fibre.ann, ∀ m, N.fibre.d u m = 0 :=
    fun _ hu ↦ mem.mp (Isometry.core_le _ hu)
  have hs : Diagonal (sourceIn hd h) (vacuumAction h v) N.fibre.d q := by
    intro z p m
    rw [vacuum_source,N.generator]
    exact hsource z p m
  have ht := intertwine_words ((vacuumAction h v).comp (targetIn hd h)) T.fibre.d q
    (fun z p m ↦ by
      rw [AlgHom.comp_apply,vacuum_target,T.generator]
      exact htarget z p m)
  intro u hu
  exact mem.mpr fun y ↦ DFunLike.congr_fun
    (right_relations (sourceIn hd h) (vacuumAction h v) N.fibre.d q
      (Isometry.core N.fibre.ann) hJ hs (targetIn hd h) (actions_commute hd h)
      T.fibre.d hspan ht u hu) y

theorem bound_of_transfer {xs ys : DualPart}
    (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs)
    (hn : N.bounded ys) (ha : transferred hd h (Isometry.core N.fibre.ann) ≤ T.fibre.ann) :
    T.bounded xs :=
  ((AV.enveloping (matrixLie P)).antitone ha).trans
    (transferred_bound hd h _ (Isometry.core_stable _) (stable_variety N.fibre.ann hn) hi)

omit [FiniteDimensional ℂ V] in
theorem image_ann {U : Type} [AddCommGroup U] [Module ℂ U] (R : HC t U)
    (f : Y →ₗ[ℂ] U) (hf : Function.Surjective f) (he : HC.Respects T R f) :
    T.fibre.ann ≤ R.fibre.ann := by
  intro u hu
  apply mem.mpr
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact (he.enveloping u x).symm.trans ((congrArg f (mem.mp hu x)).trans (map_zero f))

end BMSZ.AC.IdealTransfer
