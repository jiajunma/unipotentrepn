import CombUnipotent.Analysis.IntegralCycleReflectionLaw
import CombUnipotent.Analysis.IntegralCompactMoves
import CombUnipotent.Analysis.IntegralFockDoubleFinite

/-! # A normalized oscillator on the compact models of a painted row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Graded BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD
open OrbitFibre OrbitFibre.Polarized
variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}

theorem kinds (k : Kind) : (∃ γ, k = ordinary γ) ∨ quaternionic k := by
  cases k
  · exact .inl ⟨.Bplus,rfl⟩
  · exact .inl ⟨.C,rfl⟩
  · exact .inl ⟨.D,rfl⟩
  · exact .inl ⟨.M,rfl⟩
  · exact .inr rfl
  exact .inr rfl

theorem star_linear (hd : A.sig.kind = S.sig.kind.dual) (hq : quaternionic S.sig.kind) :
    root A.space A.sig.kind = 1 ∧ root S.space S.sig.kind = 1 := by
  constructor <;> apply trivial <;> cases he : S.sig.kind <;>
    simp [he,quaternionic,hd,Kind.dual] at hq ⊢

theorem source_data (hd : A.sig.kind = S.sig.kind.dual) :
    Normal (sourceCover S A) (root A.space A.sig.kind) ∧
    Correction (sourceCover S A) (root A.space A.sig.kind) := by
  rcases kinds S.sig.kind with ⟨γ,hγ⟩|hq
  · exact ⟨normal_source (ordinary_law hd hγ),correction (ordinary_law hd hγ)⟩
  rw [(star_linear hd hq).1]
  exact ⟨(star_normals (star_law hd hq)).1,star_correction (star_law hd hq)⟩

theorem target_data (hd : A.sig.kind = S.sig.kind.dual) :
    Normal (dualCover (targetCover S A)) (root S.space S.sig.kind) ∧
    Correction (dualCover (targetCover S A)) (root S.space S.sig.kind) := by
  rcases kinds S.sig.kind with ⟨γ,hγ⟩|hq
  · exact ⟨normal_target (ordinary_law hd hγ),target_correction (ordinary_law hd hγ)⟩
  rw [(star_linear hd hq).2]
  exact ⟨(star_normals (star_law hd hq)).2,target_star_correction (star_law hd hq)⟩

variable (B : Program S A) (d : A.toClassicalGroup.CoverData) (a : S.toClassicalGroup.CoverData)

abbrev inputIndex (B : Program S A) :=
  (orbitRanks_placed A.space (DualPart.momentDescent B.orbit (finrank ℂ A.V))).index
    (sourceCover S A)

abbrev outputIndex (B : Program S A) :=
  (orbitRanks_placed S.space B.orbit).index (dualCover (targetCover S A))

def inputPair (X : Smooth A) :=
  RealizedPair (inputIndex B) (lift_covers d.standard.line _) (A.native.paths d.finite)
    (root A.space A.sig.kind) X

def outputPair (Y : Smooth S) :=
  RealizedPair (outputIndex B) (lift_dual_covers a.standard.line _) (S.native.paths a.finite)
    (root S.space S.sig.kind) Y

def assignedOutput (hd : A.sig.kind = S.sig.kind.dual) : Prop :=
  S.cycles = stageCycles S (S.native.paths a.finite)
    (((outputIndex B).reduced (target_data hd).1).associated (lift_dual_covers a.standard.line _))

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
theorem model_step {η : G A →* ℂ} {ν : G S →* ℂ}
    (hη : η = root A.space A.sig.kind) (hν : ν = root S.space S.sig.kind)
    (hn : Normal (dualCover (targetCover S A)) ν)
    (R : Characters.Realization (S := S) (S.native.paths a.finite)
      (((outputIndex B).reduced hn).associated (lift_dual_covers a.standard.line _)))
    (e : RealizedPair (inputIndex B) (lift_covers d.standard.line _) (A.native.paths d.finite) η X) :
    RealizedPair (outputIndex B) (lift_dual_covers a.standard.line _) (S.native.paths a.finite)
      ν T.rep := by
  have hc := agreement a.standard.line d.standard.line T h
  have U := Native.actions c (sourceCover S A) (targetCover S A)
  rcases kinds S.sig.kind with ⟨γ,hγ⟩|hq
  · subst η ν
    exact ordinary_realized B (inputIndex B) (outputIndex B) (lift_covers d.standard.line _)
      U c T d.finite a.finite (lift_dual_covers a.standard.line _) hc hs hA hd hB D prev hγ
      (ordinary_law T.descent.dual hγ) R e
  obtain ⟨h₁,h₂⟩ := star_linear T.descent.dual hq
  rw [h₁] at hη
  rw [h₂] at hν
  subst η ν
  exact star_realized B (inputIndex B) (outputIndex B) (lift_covers d.standard.line _)
    U c T d.finite a.finite (lift_dual_covers a.standard.line _) hc hs hA hd hB D prev hq
    (star_law T.descent.dual hq) R e

include h hB D prev c in
theorem chart_step (r : assignedOutput B a T.descent.dual) (e : inputPair B d X) :
    outputPair B a T.rep :=
  model_step B d a c T h hs hA hd hB D prev rfl rfl (target_data T.descent.dual).1
    (PolynomialImage.realization r) e

theorem towers {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) :
    letI := (pullback α β).toAlgebra
    IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ) := by
  let _ := (pullback α β).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z ↦ (MvPolynomial.aeval (quadratic α β)).commutes z |>.symm

include h hB D prev in
theorem normalized_step (r : assignedOutput B a T.descent.dual) (e : inputPair B d X) :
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
  exact chart_step B d a hc T h hs hA hd hB D prev r e

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
