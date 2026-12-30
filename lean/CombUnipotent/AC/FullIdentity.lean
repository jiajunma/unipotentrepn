import CombUnipotent.AC.SmallExcessIdentity
import CombUnipotent.AC.EquivBound

/-! # Class of any realization and the two remaining analytic losses -/

noncomputable section

namespace BMSZ.AC.Bundles
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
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

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

open Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres

variable {xs : DualPart}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
  (hs : ClassicalCover s) (ht : ClassicalCover t)
  (hv : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hL : OnGenerators L)
  (h : DualPart.RegularDescent xs (finrank ℂ V)) (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : (shape P xs).Nonempty) {M : HC s X}
  (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))

include hv hL h he hx hb

theorem equality_equiv (hm : M.FiniteLength)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (N : HC t Y) (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    (E : Z.Full M ≃ₗ[ℂ] Y) (hk : HC.Respects T N E.toLinearMap)
    (F : HC.Filtration M) (U : HC.Filtration N) :
    U.Supported xs ∧ U.targetCycle ht xs =
      transferComplex hs ht L (cycle hs _ F.good.graded) := by
  obtain ⟨A⟩ := HC.filtration_nonempty (Z.finite_on_realization hs ht M hm T hr)
  obtain ⟨ha,hc⟩ := algebraic_equality Z hs ht hv hL h he hx hb T hr F A
  obtain ⟨hu,eq⟩ := hk.equiv_cycle ht hx A U ha
  exact ⟨hu,eq.symm.trans hc⟩

/-- No loss remains from the two filtered comparisons. The classes of
the kernels of the two actual projections are still present. -/
theorem two_projections (hm : M.FiniteLength)
    {Y R J : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup J] [Module ℂ J]
    (N : HC t Y) (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    (E : Z.Full M ≃ₗ[ℂ] Y) (hk : HC.Respects T N E.toLinearMap)
    {S : HC t R} {I : HC t J} (p : HC.Projection N S) (q : HC.Projection S I)
    (F : HC.Filtration M) (U : HC.Filtration N) (A : HC.Filtration S) (B : HC.Filtration I)
    (K : HC.Filtration (HC.sub p.respects.ker)) (D : HC.Filtration (HC.sub q.respects.ker)) :
    let P' := orbitBundles (dualCover t) xs
    let z := transferComplex hs ht L (cycle hs _ F.good.graded)
    let i := B.targetCycle ht xs
    U.Supported xs ∧ A.Supported xs ∧ B.Supported xs ∧ K.Supported xs ∧ D.Supported xs ∧
    U.targetCycle ht xs = z ∧ A.targetCycle ht xs + K.targetCycle ht xs = z ∧
    z - i = D.targetCycle ht xs + K.targetCycle ht xs ∧
    (complexRank P' i = complexRank P' z ↔ i = z) ∧
    (i = z ↔ D.targetCycle ht xs = 0 ∧ K.targetCycle ht xs = 0) := by
  obtain ⟨hu,eq⟩ := equality_equiv Z hs ht hv hL h he hx hb hm N T hr E hk F U
  obtain ⟨hk',ha,ep⟩ := p.formula ht hx U hu A K
  obtain ⟨hd,hi,eq'⟩ := q.formula ht hx A ha B D
  refine ⟨hu,ha,hi,hk',hd,eq,ep.symm.trans eq,?_⟩
  rw [← eq]
  have h0 := Homogeneous.actual_zero (orbitBundles (dualCover t) xs)
  have hc := chain (m := 0) (z := U.targetCycle ht xs) (l := fun _ ↦ 0)
    (B.actual_target ht hi) (K.actual_target ht hk') (D.actual_target ht hd)
    h0 (fun _ ↦ h0) ep eq' (by simp)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hsub,hrank,hker⟩ := hc
  exact ⟨by simpa using hsub,hrank,by simpa using hker⟩

end BMSZ.AC.Bundles
