import CombUnipotent.Analysis.ThetaMultiplicity
import CombUnipotent.Analysis.IntegralCycleFamilyLowerGroups

/-!
# The full Hausdorff lift of a filtered source

Only the polynomial actions and the nilpotent cones are needed. The two
cone ideals use their own dimensions. No assertion about the descent
of a particular orbit, or about the size of either member, enters here.
-/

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

namespace SmoothTheta
open SquareRoot

section Fock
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
theorem fock [T2Space X] (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths fA) A.native.K.subtype (⇑r) F)
    (hext : Cycle.Extends s ρ g.compact)
    {m : ℕ} (hm : power F.Gr (output A.space (List.replicate (finrank ℂ A.V) 1)) m = ⊥) :
    ∃ L, Layers.Good (S.native.paths fS) S.native.K.subtype (Symplectic.full Ω r) L := by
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
  have hd := InductionStep.multiplicity_of_nilpotent_support (dk := A.dk) (dl := S.dk) Ω U c ha ρ hρ g
    (fun k ↦ congrFun he k) R hm τ hτ hφ hu.strong hu.average continuous_subtypeVal
  obtain ⟨_,_,_,_,hg,_,_,_⟩ := U.lemma_8_4 d ha (PolynomialActions.chart c)
    c.source_map c.target_map ρ hρ g (fun k ↦ congrFun he k) R
  obtain ⟨L,l,_,_,_⟩ := hφ.graded (dl := S.dk) α β c.source_map c.target_map
    continuous_subtypeVal (Fock.dense_alg g hu.strong hu.average) hd hg
  exact ⟨L,l⟩

end Fock

/-- The chart interface also records a list and two numerical identities.
Supply those independently of the support ideals. This list is never
used as a nilpotent orbit label. -/
theorem chart_indices (n m : ℕ) : ∃ ns : DualPart, ns.RegularDescent n ∧ ns.sum = m := by
  by_cases h : n ≤ m
  · exact ⟨[m - n, n], Or.inl (by simp), by simp [Nat.sub_add_cancel h]⟩
  exact ⟨[0, 0, m], Or.inr ⟨by simpa using Nat.lt_of_not_ge h, rfl⟩, by simp⟩

variable {S A : ClassicalGroup} (a : S.CoverData) (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  (hn : Two.Normalized Ω a.standard.line d.standard.line)

include D hn in
theorem filtered
    (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑r) F)
    (hext : Cycle.Extends (src S A) (compact d.standard.line) g.compact)
    (hm : QuotientDual.Admissible A.dk A.native.K.subtype r) :
    ∃ L, Layers.Good (S.native.paths a.finite) S.native.K.subtype (Symplectic.full Ω r) L := by
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let b := W.subtype.comp f.toLinearMap
  let u := (S.space.bilAdjoint A.space).comp b
  let _ := (pullback u b).toAlgebra
  let _ := (pullback b u).toAlgebra
  have h₁ := SquareRoot.towers u b
  have h₂ := SquareRoot.towers b u
  have hb : LinearMap.range b = W := by
    unfold b
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hk : LinearMap.ker b = ⊥ :=
    LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp f.injective)
  obtain ⟨ns,hd,ht⟩ := chart_indices (finrank ℂ A.V) (finrank ℂ S.V)
  have c : Polarized S.space A.space ns u b := ⟨D.howe,hb,hk,fun _ ↦ rfl,hd,ht,rfl,rfl⟩
  have := hu.separated
  obtain ⟨m,hm'⟩ := NilSupport.annihilates d g hu hm hext 0
  have hs : power F.Gr (output A.space (List.replicate (finrank ℂ A.V) 1)) m = ⊥ := by
    simpa [Polarized.input,Polarized.output,DualPart.momentDescent,A.rank] using hm'
  exact fock (t := tgt S A) a.finite Ω d.finite (src_covers d.standard.line S)
    (tgt_covers a.standard.line A)
    (agreement a.standard.line d.standard.line hn) D (Native.actions c (src S A) (tgt S A))
    c hu g hext hs

end SmoothTheta

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
