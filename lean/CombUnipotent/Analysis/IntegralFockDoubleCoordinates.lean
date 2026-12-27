import CombUnipotent.Analysis.IntegralFockDoubleEquiv

/-! # Independence of matrix coordinates under standard-group transport -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.MatrixChange
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U : ClassicalGroup} (D : MatrixChange A U) (a : A.CoverData) (u : U.CoverData)

theorem gram (g : A.space.realGroup) :
    D.conjugate (A.space.polarGram g) = U.space.polarGram (D.conjugate g) := by
  have h : D.conjugate A.space.inverter = U.space.inverter := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    change D.e (A.space.L (D.e.symm y)) = U.space.L y
    rw [D.grade,D.e.apply_symm_apply]
  simp only [ClassicalSpace.polarGram,map_mul,map_inv,h]

theorem conjugate_power (g : A.space.realGroup) (n : ℕ) :
    (D.conjugate g).val.toLinearMap ^ n = D.e.conj (g.val.toLinearMap ^ n) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := D.e.surjective y
  change _ = D.e ((g.val.toLinearMap ^ n) (D.e.symm (D.e x)))
  rw [D.e.symm_apply_apply]
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,
      LinearEquiv.coe_toLinearMap,conjugate_apply,D.e.symm_apply_apply]
    rfl

theorem cartan (s : Signature) (ha : s.Fits A.space) (hu : s.Fits U.space)
    (g : A.G) (v : U.G) (he : U.native.cover.proj v = D.project g) :
    U.matrix.coord s hu (U.native.cover.proj v) =
      A.matrix.coord s ha (A.native.cover.proj g) := by
  rw [he]
  obtain ⟨hu₀,hu₁⟩ := U.matrix.coord_ordered s hu (D.project g)
  obtain ⟨ha₀,ha₁⟩ := A.matrix.coord_ordered s ha (A.native.cover.proj g)
  refine Weights.moments_injective (c := s.copies) (z := s.zeroWeights)
    (by rcases s.copies_cases with h|h <;> omega) hu₀ ha₀ hu₁ ha₁ ?_
  funext k
  rw [← (U.matrix.coord_singular s hu _).moments,
    ← (A.matrix.coord_singular s ha _).moments]
  have hm : U.matrix.rep (D.project g) = D.conjugate (A.matrix.rep (A.native.cover.proj g)) :=
    D.project_eq g
  rw [hm,← D.gram,D.conjugate_power,LinearMap.trace_conj']

theorem coordinates (g : A.G) (v : U.G) (he : U.native.cover.proj v = D.project g) :
    HEq (U.native.coord v) (A.native.coord g) := by
  have e (s : Signature) (hs : s = U.sig) (hu : s.Fits U.space) :
      HEq (U.native.coord v) (U.matrix.coord s hu (U.native.cover.proj v)) := by
    subst s
    rfl
  let hu : A.sig.Fits U.space := D.sig.symm ▸ U.native.matched.fits
  exact (e A.sig D.sig hu).trans (heq_of_eq (D.cartan A.sig A.native.matched.fits hu g v he))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.MatrixChange
