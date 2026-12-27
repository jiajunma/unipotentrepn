import CombUnipotent.Analysis.IntegralCycleFamilyLower

/-! # The smaller graded presentation from the smooth Fock comparison -/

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

namespace Lower

variable {G H : Type} [Group G] [Group H] {S A : ClassicalGroup} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {τ : S.native.K → H}
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} (Ω : Oscillator (S.G × A.G) l)
  (fA : (A.native.cover.proj.ker : Set A.G).Finite)
  {ρ : A.native.K → G} (hρ : Covers s ρ) (hτ : Covers t τ)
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

include D hK hρ hτ U c in
/-- The second full lift has the smaller presentation. The input is an
ordinary algebraic compact extension of a good filtration and a bound
on its support. Finite compact multiplicity follows for the target. -/
theorem fock [T2Space X] (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths fA) A.native.K.subtype (⇑r) F)
    (hext : Cycle.Extends s ρ g.compact)
    {m : ℕ} (hm : power F.Gr (Polarized.input A.space xs) m = ⊥)
    {k : ℕ} (hk : A.sig.dim + 2 = k) :
    Smaller.{_,_,_,_,_,0,0,0,0} (S.native.paths fS) S.native.K.subtype k
      (Symplectic.full Ω r) := by
  obtain ⟨v,he,d,ha⟩ := hext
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
  obtain ⟨_,_,_,_,hg,p,hp,_⟩ := U.lemma_8_4 d ha (PolynomialActions.chart c)
    c.source_map c.target_map ρ hρ g (fun k ↦ congrFun he k) R
  obtain ⟨L,l,q,hq,_⟩ := hφ.graded (dl := S.dk) α β c.source_map c.target_map
    continuous_subtypeVal (Fock.dense_alg g hu.strong hu.average) hd hg
  exact .mk L l (by rw [A.rank]; exact hk)
    (graded (q.comp p) c.target_map (hq.comp hp))

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
