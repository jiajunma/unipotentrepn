import CombUnipotent.Analysis.IntegralFockCross

/-! # The algebraic lift in the polynomial realization, with all source Lie relations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



open Fock

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  (R : Fock.Oscillator P Q β) (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)

variable {X K L D : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype D] {F : Layers V X} {Y : Paths V L D}
  {i : K →* L} {r : L → X →L[ℂ] X}
  (j : K → G) (hF : Layers.Good Y i r F)
  (A : Q.g → Module.End ℂ (alg F))
  (hA : ∀ u (x : alg F), (A ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩ x).val =
    F.act u x.val)

def algebraicCompact (hF : Layers.Good Y i r F) (k : K) : Module.End ℂ (alg F) :=
  ((r (i k)).toLinearMap.comp (alg F).subtype).codRestrict _ (by
    intro x
    obtain ⟨n,hx⟩ := mem_alg.mp x.prop
    exact mem_alg.mpr ⟨n,hF.stable n k x.val hx⟩)

def joint (U : PolynomialActions s t β a b) (R : Fock.Oscillator P Q β)
    (hd : P.IsHoweDual Q) (j : K → G) (hF : Layers.Good Y i r F)
    (A : Q.g → Module.End ℂ (alg F)) : Fock.Joint F ι Q.g K where
  oscillator Y := R.derived hd 0 Y.val
  source := A
  compact k := U.linearAction (j k)
  move := algebraicCompact hF

def infinitesimal (U : PolynomialActions s t β a b) (R : Fock.Oscillator P Q β)
    (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (hα : MomentAction V ι) (j : K → G) (hF : Layers.Good Y i r F)
    (A : Q.g → Module.End ℂ (alg F))
    (hA : ∀ u (x : alg F), (A ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩ x).val =
      F.act u x.val) :
    U.InfinitesimalData j hF (U.joint R hd j hF A) where
  heisenberg := R
  key u := ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩
  target u := R.derived hd (traceDirection P u).val 0
  source := hA
  src u := R.derived_covariance hd ho P.g.zero_mem (traceDirection Q u).prop.1
  tgt u := R.derived_covariance hd ho (traceDirection P u).prop.1 Q.g.zero_mem
  central u := {
    lie := fun Y p ↦ DFunLike.congr_fun
      (R.derived_commute hd ho (Y := Y.val) (traceDirection P u).prop.1).eq p
    compact := fun k p ↦ DFunLike.congr_fun
      (U.left R hd ho (j k) (traceDirection P u).val).eq.symm p }
  move _ _ := rfl
  compact _ _ := rfl
  tgtLie l k p := DFunLike.congr_fun (U.right R hd ho hα l k.val).eq p

def realization (U : PolynomialActions s t β a b) (C : Fock.Chart P Q α β)
    (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (j : K → G) (hF : Layers.Good Y i r F)
    (A : Q.g → Module.End ℂ (alg F))
    (hA : ∀ u (x : alg F), (A ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩ x).val =
      F.act u x.val) :
    Fock.Representation hF
      (U.joint (Classical.choice (Oscillator.exists_oscillator C)) C.dual j hF A)
      (b.along j) :=
  (U.infinitesimal _ C.dual ho (of_pullback α β hα) j hF A hA).representation C ho hα hβ

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
