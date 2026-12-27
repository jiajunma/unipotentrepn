import CombUnipotent.Analysis.IntegralCycleReflectionNative
import CombUnipotent.Analysis.IntegralTenCase

/-! # Full upper bounds on the smooth lift and its integral quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {G H : Type} [Group G] [Group H] {S A : ClassicalGroup} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {w : MarkedCycle}
  (J : Indexed (dualCover t) (orbitRanks S.space xs))
  {τ : S.native.K → H} (hτ : Covers (dualCover t) τ)
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)

/-- A bound in the complete stabilizer group, with its marked geometric prediction.
The good filtration belongs to the actual analytic action. -/
def Dominated (v : S.G →* (X →L[ℂ] X)) (ν : H →* ℂ) (w : MarkedCycle) : Prop :=
  MultiplicityFree w ∧ ∃ (Y : (full (dualCover t) (orbitRanks S.space xs)).K)
    (F : Layers S.V X)
    (f : Layers.Good (S.native.paths fS) S.native.K.subtype (⇑v) F),
    (Y,w) ∈ paired (dualCover t) (orbitRanks S.space xs) S.sig.kind ν ∧
    Valid (dualCover t) τ xs f.compact ∧ (associated J hτ).value f.compact ≤ Y

variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} (Ω : Oscillator (S.G × A.G) l)
  (fA : (A.native.cover.proj.ker : Set A.G).Finite)
  {ρ : A.native.K → G} (hρ : Covers s ρ)
  (hK : PolynomialActions.CompactAgreement Ω s t S.native.defining.data.rep
    A.native.defining.data.rep A.native.K.subtype S.native.K.subtype ρ τ)
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (U : PolynomialActions s t β aa bb) (c : Polarized S.space A.space xs α β)

include D hK hρ U c in
/-- The smooth full lift already satisfies the full geometric upper bound.
No integral, lower estimate or equality in the doubling argument is used. -/
theorem smooth [T2Space X] (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths fA) A.native.K.subtype (⇑r) F)
    {v : G → F.Gr →+ F.Gr} {d : Polarized.Compatible s v} {m : ℕ}
    (he : v ∘ ρ = g.compact) (ha : d.Algebraic) (hm : power F.Gr (input A.space xs) m = ⊥)
    (hp : PairedPrediction U c J d m S.sig.kind ν w) (hw : MultiplicityFree w) :
    Dominated J hτ fS (Symplectic.full Ω r) ν w := by
  have hfA : Finite ↥(show A.G →* A.space.realGroup from A.native.defining.data.rep).ker :=
    A.native.finite_defining fA
  have hfS : Finite ↥(show S.G →* S.space.realGroup from S.native.defining.data.rep).ker :=
    S.native.finite_defining fS
  obtain ⟨M⟩ := Fock.Oscillator.exists_oscillator (PolynomialActions.chart c)
  obtain ⟨_,R,_,_,_,hφ⟩ := U.witness (PolynomialActions.chart c) c.onto
    c.source_map c.target_map g D.basis D.implements hK
    (Fock.Schrodinger.WeylAlong.source_axes (Q := A.space) (η := A.native.defining.data.rep)
      M c.injective c.onto D.implements (A.native.axes fA))
    (Fock.Schrodinger.WeylAlong.target_axes (P := S.space) (σ := S.native.defining.data.rep)
      M c.injective c.onto D.implements (S.native.axes fS))
  have hd := InductionStep.multiplicity_of_fock (dk := A.dk) (dl := S.dk) Ω U c ha ρ hρ g
    (fun k ↦ congrFun he k) R hm τ hτ hφ hu.strong hu.average continuous_subtypeVal
  obtain ⟨_,_,_,_,hg,_⟩ := U.lemma_8_4 d ha (PolynomialActions.chart c)
    c.source_map c.target_map ρ hρ g (fun k ↦ congrFun he k) R
  obtain ⟨L,l,q,hq,eq⟩ := hφ.graded (dl := S.dk) α β c.source_map c.target_map
    continuous_subtypeVal (Fock.dense_alg g hu.strong hu.average) hd hg
  have := Polarized.graded_noetherian g
  obtain ⟨_,_,hz,hb⟩ := Polarized.theorem_8_17 U d ha c ρ hρ g
    (fun k ↦ congrFun he k) R hm (formula J hτ)
  have hv : (associated J hτ).valid (R.action α β c.source_map c.target_map ∘ τ) := hz
  obtain ⟨hl,hq'⟩ := Associated.of_surjection hv q hq eq
  exact ⟨hw,_,L,l,hp.2,hl,hq'.trans hb⟩

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {E : Pairing X Y} {P₁ : Seminorm ℂ (CompletedTensor X (Model l))}
  {P₂ : Seminorm ℂ (CompletedTensor Y (Model l))} {C : ℝ}

/-- Every first integral quotient inherits the same upper class. -/
theorem project (h : Dominated J hτ fS (Symplectic.full Ω r) ν w)
    (I : MatrixIntegral A.dg (Symplectic.coefficients r E) (fun a ↦ Ω.coeff (1,a)) P₁ P₂ C) :
    Dominated J hτ fS ((Symplectic.target Ω).onQuotient I) ν w := by
  have hRight := A.right
  obtain ⟨hw,Z,F,f,hp,hv,hb⟩ := h
  obtain ⟨L,g,q,hq,eq⟩ :=
    Fock.Analytic.integral_graded (dl := S.dk) I continuous_subtypeVal f
  have hv' : (associated J hτ).valid f.compact := hv
  obtain ⟨hg,hq'⟩ := Associated.of_surjection hv' q hq eq
  exact ⟨hw,Z,L,g,hp,hg,hq'.trans hb⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
