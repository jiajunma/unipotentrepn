import CombUnipotent.Analysis.IntegralFockLinearize

/-! # A presentation by source compact relations and noncompact infinitesimal directions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Fock Heisenberg Symplectic Fock.Schrodinger
open scoped Classical

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G Q} {t : PolarOrbit.Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {l : ℕ} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l} {R : Fock.Oscillator P Q β}
  {φ : Pol ι →ₗ[ℂ] Model l}

variable {X K L I J G' H' : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype I] [Fintype J] [Group G'] [Group H']
  {F : Layers V X} {Y : Paths V H' I} {Y' : Paths W G' J} {i : K →* H'}
  {j : L →* G'} {r : H' →* (X →L[ℂ] X)} {k : K → G} {τ : L → H}
  {hF : Layers.Good Y i r F}

def noncompact (F : Layers V X) (u : Coordinate V) : Module.End ℂ (alg F) :=
  ((F.act u).comp (alg F).subtype).codRestrict _ (by
    intro x
    obtain ⟨n,hx⟩ := mem_alg.mp x.prop
    exact mem_alg.mpr ⟨n+1,F.step u n _ hx⟩)

def traceJoint (U : PolynomialActions s t β a b) (R : Fock.Oscillator P Q β)
    (hd : P.IsHoweDual Q) (k : K → G) (hF : Layers.Good Y i r F) :
    Fock.Joint F ι (Coordinate V) K where
  oscillator u := R.derived hd 0 (traceDirection Q u).val
  source := noncompact F
  compact z := U.linearAction (k z)
  move := algebraicCompact hF

def traceData (U : PolynomialActions s t β a b) (R : Fock.Oscillator P Q β)
    (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)
    (hα : MomentAction V ι) (k : K → G) (hF : Layers.Good Y i r F) :
    U.InfinitesimalData k hF (U.traceJoint R hd k hF) where
  heisenberg := R
  key u := u
  target u := R.derived hd (traceDirection P u).val 0
  source _ _ := rfl
  src u := R.derived_covariance hd ho P.g.zero_mem (traceDirection Q u).prop.1
  tgt u := R.derived_covariance hd ho (traceDirection P u).prop.1 Q.g.zero_mem
  central u := {
    lie := fun z p ↦ DFunLike.congr_fun
      (R.derived_commute hd ho (Y := (traceDirection Q z).val) (traceDirection P u).prop.1).eq p
    compact := fun z p ↦ DFunLike.congr_fun
      (U.left R hd ho (k z) (traceDirection P u).val).eq.symm p }
  move _ _ := rfl
  compact _ _ := rfl
  tgtLie l z p := DFunLike.congr_fun (U.right R hd ho hα l (traceDirection Q z).val).eq p

omit [Fintype J] in
theorem InfinitesimalData.target_eq {U : PolynomialActions s t β a b}
    {D₀ : Fock.Joint F ι J K} (B : U.InfinitesimalData k hF D₀)
    (C : Fock.Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α) (u : Coordinate W) :
    ((B.representation C ho hα hβ).tgtTail u).op (creation u) = B.target u :=
  (Fock.Oscillator.target C ho hβ u (B.tgt u)).choose_spec.symm

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
