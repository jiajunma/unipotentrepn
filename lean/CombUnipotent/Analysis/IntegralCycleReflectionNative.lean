import CombUnipotent.Analysis.IntegralCycleReflectionAmbient
import CombUnipotent.Analysis.IntegralCycleReflectionIntegral
import CombUnipotent.Analysis.IntegralCompactAssignment
import CombUnipotent.Analysis.IntegralCompactLift
import CombUnipotent.Analysis.IntegralFockHalfAxis
import CombUnipotent.Analysis.IntegralCycleGradedLaw

/-! # The full comparison for the oscillator of an actual induction step -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {G H : Type} [Group G] [Group H] {S A : Stage} {x : ℕ} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType}
  (B : Program S A)
  (L : Indexed s (source A.space B.orbit))
  (J : Indexed (dualCover t) (orbitRanks S.space B.orbit))
  {ρ : A.native.K → G} (hρ : Covers s ρ)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (U : PolynomialActions s t β aa bb) (c : Polarized S.space A.space B.orbit α β)
  {X : Smooth A} {p : Paint (x :: xs)} (T : InductionStep.Theta S X x)
  (fA : (A.native.cover.proj.ker : Set A.G).Finite)
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)
  {τ : S.native.K → H} (hτ : Covers (dualCover t) τ)
  (hK : PolynomialActions.CompactAgreement T.Ω s t S.native.defining.data.rep
    A.native.defining.data.rep A.native.K.subtype S.native.K.subtype ρ τ)
  (hu : Layers.Admits A.dk A.native.K.subtype X.π) {b : Witness X} (I : T.Integral b)

include hρ hK hu in
theorem native_compared (hν : Normal (dualCover t) ν)
    {F : Layers A.V X.E} (g : Layers.Good (A.native.paths fA) A.native.K.subtype (⇑T.input) F)
    {v : G → F.Gr →+ F.Gr} {d : Polarized.Compatible s v} {r : ℕ}
    (he : v ∘ ρ = g.compact) (ha : d.Algebraic) (hm : power F.Gr (input A.space B.orbit) r = ⊥)
    (hp : PairedPrediction U c J d r S.sig.kind ν (predicted B)) :
    compared J hτ (S.native.paths fS) hν ((Symplectic.target T.Ω).onQuotient I.matrix)
      (Symplectic.full T.Ω T.input) (predicted B) := by
  have hRight := A.right
  have hfA : Finite ↥(show A.G →* A.space.realGroup from A.native.defining.data.rep).ker :=
    A.native.finite_defining fA
  have hfS : Finite ↥(show S.G →* S.space.realGroup from S.native.defining.data.rep).ker :=
    S.native.finite_defining fS
  have hi := twist_admits hu continuous_subtypeVal T.before
  obtain ⟨D,R,F',f,L',l,hv,hy⟩ :=
    integral_axes (σ := S.native.defining.data.rep) (δ := A.native.defining.data.rep)
      (dk := A.dk) (dl := S.dk) J hτ hν U c T.Ω ha ρ hρ g
      (fun k ↦ congrFun he k) hm T.pair.basis T.pair.implements hK
      (A.native.axes fA) (S.native.axes fS) hi.strong hi.average continuous_subtypeVal I.matrix
  rw [hp.1.1] at hy
  exact ⟨L',l,F',f,_,_,hv,hp.2,hy⟩

variable (ch : T.Characters p) (hs : p.Realizes S) (hA : p.tail.Realizes A)
  (hd : 2 ≤ S.sig.dim) (hB : B = p.program hs hA hd)

include hK hu ch hB U c in
theorem ordinary_native (hk : S.sig.kind = ordinary γ)
    (a : Vacuum s t γ A.space.gradingSignature S.space.gradingSignature η ν)
    (h : RealizedPair L hρ (A.native.paths fA) η X) :
    compared J hτ (S.native.paths fS) (normal_target a)
      ((Symplectic.target T.Ω).onQuotient I.matrix)
      (Symplectic.full T.Ω T.input) (predicted B) := by
  obtain ⟨F,g,v,d,r,he,ha,hm,hp⟩ :=
    ordinary_selected B L J hρ U c (doubles A fA) (fun k ↦ (hK.src k).symm)
      T ch hs hA hd hB hk a h
  exact native_compared B J hρ U c T fA fS hτ hK hu I (normal_target a) g he ha hm hp

include hK hu ch hB U c in
theorem star_native (hq : quaternionic S.sig.kind) (a : StarVacuum s t)
    (h : RealizedPair L hρ (A.native.paths fA) 1 X) :
    compared J hτ (S.native.paths fS) (star_normals a).2
      ((Symplectic.target T.Ω).onQuotient I.matrix)
      (Symplectic.full T.Ω T.input) (predicted B) := by
  obtain ⟨F,g,v,d,r,he,ha,hm,hp⟩ :=
    star_selected B L J hρ U c (doubles A fA) (fun k ↦ (hK.src k).symm)
      T ch hs hA hd hB hq a h
  exact native_compared B J hρ U c T fA fS hτ hK hu I (star_normals a).2 g he ha hm hp

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
