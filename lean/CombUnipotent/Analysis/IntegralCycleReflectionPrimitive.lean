import CombUnipotent.Analysis.IntegralCycleReflectionReading

/-! # Full realizations using only the weak clause of the underlying cycle theory -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Graded BMSZ.Orbit.MYD OrbitFibre OrbitFibre.Polarized _root_.ILS
open BMSZ.Cayley.KS QuotientDual
open scoped Fibres
attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
  (B : Program S A) (d : A.toClassicalGroup.CoverData) (a : S.toClassicalGroup.CoverData)

variable {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (c : Polarized S.space A.space B.orbit α β)
  (T : InductionStep.Theta S X x) (h : Two.Normalized T.Ω a.standard.line d.standard.line)
  (hs : p.Realizes S) (hA : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  (hB : B = p.program hs hA hd) (D : T.RowData hs hA) (prev : Built p.tail X)

include h hB D prev c in
theorem actual_compared {η : G A →* ℂ} {ν : G S →* ℂ}
    (hη : η = root A.space A.sig.kind) (hν : ν = root S.space S.sig.kind)
    (hn : Normal (dualCover (targetCover S A)) ν)
    {b : Witness X} (I : T.Integral b)
    (e : RealizedPair (inputIndex B) (lift_covers d.standard.line _) (A.native.paths d.finite) η X) :
    compared (outputIndex B) (lift_dual_covers a.standard.line _) (S.native.paths a.finite) hn
      ((Symplectic.target T.Ω).onQuotient I.matrix)
      (Symplectic.full T.Ω T.input) (predicted B) := by
  have hc := agreement a.standard.line d.standard.line T h
  have U := Native.actions c (sourceCover S A) (targetCover S A)
  rcases kinds S.sig.kind with ⟨γ,hγ⟩|hq
  · subst η ν
    exact ordinary_native B (inputIndex B) (outputIndex B) (lift_covers d.standard.line _)
      U c T d.finite a.finite (lift_dual_covers a.standard.line _) hc (built_admits prev)
      I D.characters hs hA hd hB hγ (ordinary_law T.descent.dual hγ) e
  obtain ⟨h₁,h₂⟩ := star_linear T.descent.dual hq
  rw [h₁] at hη
  rw [h₂] at hν
  subst η ν
  exact star_native B (inputIndex B) (outputIndex B) (lift_covers d.standard.line _)
    U c T d.finite a.finite (lift_dual_covers a.standard.line _) hc (built_admits prev)
    I D.characters hs hA hd hB hq (star_law T.descent.dual hq) e

include h hB D prev c in
theorem chart_rank (r : RankFormula a B.orbit) (e : inputPair B d X) :
    outputPair B a T.rep := by
  subst B
  obtain ⟨_,hp,y⟩ := prev.induction
  obtain ⟨b⟩ := y.unitary
  obtain ⟨I⟩ := T.integral_exists b hp
  obtain ⟨ha,hs',_,k⟩ := D.large hd
  have ht := D.characters.actions hs hA hd ha hs'
  have hm := comparison_integral T ht k hp y (prev.unique y) I
  have hv := target_data T.descent.dual
  have hτ := lift_dual_covers a.standard.line (-Two.exponent S.sig.kind (Two.imbalance A.sig))
  have hy := actual_compared _ d a c T h hs hA hd rfl D prev rfl rfl hv.1 I e
  exact output_pair (outputIndex _) hτ hv.1 hv.2 T D.characters hs hA hd
    (doubles S a.finite) (fun _ ↦ rfl) (read_compared a _ hτ hv.1 r hy hm)

include h hB D prev in
theorem rank_step (r : RankFormula a B.orbit) (e : inputPair B d X) :
    outputPair B a T.rep := by
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let b := W.subtype.comp f.toLinearMap
  let l := (S.space.bilAdjoint A.space).comp b
  let _ := (pullback l b).toAlgebra
  let _ := (pullback b l).toAlgebra
  have h₁ := towers l b
  have h₂ := towers b l
  have hv : LinearMap.range b = W := by
    unfold b
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hw : LinearMap.ker b = ⊥ :=
    LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp f.injective)
  have hr : DualPart.RegularDescent B.orbit (finrank ℂ A.V) := by
    rw [A.dimension_eq]
    exact B.setup.good.1
  have ht : B.orbit.sum = finrank ℂ S.V := B.dim.symm.trans S.dimension_eq.symm
  have hc : Polarized S.space A.space B.orbit l b :=
    ⟨T.pair.howe,hv,hw,fun _ ↦ rfl,hr,ht,rfl,rfl⟩
  exact chart_rank B d a hc T h hs hA hd hB D prev r e

include hd in
theorem rank_painted (h : Two.Normalized T.Ω a.standard.line d.standard.line)
    (D : T.RowData hs hA) (prev : Built p.tail X)
    (r : RankFormula a (orbit p)) (e : pairedAt d (orbit p.tail) X) :
    pairedAt a (orbit p) T.rep := by
  rw [← orbit_target hs hA hd] at r
  exact from_target hs hA hd a (rank_step _ d a T h hs hA hd rfl D prev r
    (to_source hs hA hd d e))

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
