import CombUnipotent.Analysis.IntegralFockBound
import CombUnipotent.Analysis.IntegralFockCovariance

/-! # Lemma 8.4 and the regular bound from infinitesimal Heisenberg covariance -/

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
  {X K L D J : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype D] {F : Layers V X} {Y : Paths V L D}
  {i : K →* L} {r : L → X →L[ℂ] X} {D₀ : Fock.Joint F ι J K} {j : K → G}
  {hF : Layers.Good Y i r F}

/-- Infinitesimal input on the polynomial Heisenberg representation.
The source relations may be indexed by the full complex Lie algebra.
No hypothesis on the principal symbols or on the polynomial filtration
of any of the Lie operators is imposed. -/
structure InfinitesimalData (U : PolynomialActions s t β a b) (j : K → G)
    (hF : Layers.Good Y i r F) (D₀ : Fock.Joint F ι J K) where
  heisenberg : Fock.Oscillator P Q β
  key : Coordinate V → J
  target : Coordinate W → Module.End ℂ (Pol ι)
  source : ∀ u (x : alg F), (D₀.source (key u) x).val = F.act u x.val
  src : ∀ u, heisenberg.Intertwines (D₀.oscillator (key u)) 0 (traceDirection Q u).val
  tgt : ∀ u, heisenberg.Intertwines (target u) (traceDirection P u).val 0
  central : ∀ u, D₀.Central (target u)
  move : ∀ k (x : alg F), (D₀.move k x).val = r (i k) x.val
  compact : ∀ k p, D₀.compact k p = a (j k) p
  tgtLie : ∀ l k p, b.move l (D₀.oscillator k p) = D₀.oscillator k (b.move l p)

namespace InfinitesimalData
variable {U}

def representation (R : U.InfinitesimalData j hF D₀) (C : Fock.Chart P Q α β)
    (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α) :
    Fock.Representation hF D₀ (b.along j) where
  key := R.key
  source := R.source
  srcTail u := (Fock.Oscillator.source C ho hα u (R.src u)).choose
  tgtTail u := (Fock.Oscillator.target C ho hβ u (R.tgt u)).choose
  srcWeyl u := (Fock.Oscillator.source C ho hα u (R.src u)).choose_spec
  tgtCentral u := by
    rw [← (Fock.Oscillator.target C ho hβ u (R.tgt u)).choose_spec]
    exact R.central _
  move := R.move
  compact := R.compact
  srcDegree k := by
    obtain ⟨q,_,h⟩ := U.source (j k)
    exact Fock.degree_of_pull h
  tgtDegree l := by
    obtain ⟨q,_,h⟩ := U.target l
    exact Fock.degree_of_pull h
  tgtLie := R.tgtLie

end InfinitesimalData

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
