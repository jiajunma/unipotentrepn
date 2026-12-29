import CombUnipotent.AC.QuotientLoss
import CombUnipotent.AC.NativeSignatures

/-! # The cycle of an isomorphic realization and its support -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {xs ys : DualPart}

open OrbitFibre
open Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres

namespace HC

theorem Filtration.target_zero {M : HC s X} [Subsingleton X]
    (F : Filtration M) (hs : ClassicalCover s) (xs : DualPart) :
    F.targetCycle hs xs = 0 := by
  have : Subsingleton F.levels.Gr := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u,rfl⟩ := F.levels.lower.mkQ_surjective x
    obtain ⟨v,rfl⟩ := F.levels.lower.mkQ_surjective y
    rw [Subsingleton.elim u v]
  unfold targetCycle Bundles.cycle
  obtain ⟨_,hz⟩ := (Mixed.classes (dualCover s) xs).zero (N := F.levels.Gr) F.good.graded
  rw [hz,map_zero]

/-- Both filtrations are arbitrary. The strict image filtration is used
only to compare their cycles. -/
theorem Respects.equiv_cycle {M : HC s X} {N : HC s Y} {E : X ≃ₗ[ℂ] Y}
    (he : Respects M N E.toLinearMap) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : Filtration M) (U : Filtration N)
    (h : F.Supported xs) :
    U.Supported xs ∧ F.targetCycle hs xs = U.targetCycle hs xs := by
  let p : Projection M N := ⟨E.toLinearMap,he,E.surjective⟩
  have : Subsingleton p.p.ker := by
    refine ⟨fun x y ↦ Subtype.ext (E.injective ?_)⟩
    exact (LinearMap.mem_ker.mp x.prop).trans (LinearMap.mem_ker.mp y.prop).symm
  obtain ⟨_,hu,e⟩ := p.formula hs hx F h U (p.kernel F)
  rw [(p.kernel F).target_zero hs xs,add_zero] at e
  exact ⟨hu,e⟩

end HC

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

/-- The moment inclusion controls all good filtrations on any
equivariantly isomorphic copy of the full quotient. -/
theorem Model.supported_equiv (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hx : (shape P xs).Nonempty)
    (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs)
    (M : HC s X) (hm : M.FiniteLength) (hp : M.bounded ys)
    (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    (N : HC t Y) (E : Z.Full M ≃ₗ[ℂ] Y) (he : HC.Respects T N E.toLinearMap)
    (U : HC.Filtration N) :
    U.Supported xs := by
  obtain ⟨F⟩ := HC.filtration_nonempty hm
  obtain ⟨_,h⟩ := F.supported_of_bounded hp
  obtain ⟨D,g,d,hD⟩ := Z.graded_bounded hi M hs.sheets F.good F.agrees h
  have hk : (T.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  rw [← hk] at g
  let A : HC.Filtration T := ⟨D,g,fun u ↦ (d u).trans (hr.2 _).symm⟩
  exact (he.equiv_cycle ht hx A U hD).1

end BMSZ.AC
