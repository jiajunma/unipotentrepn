import CombUnipotent.LeviExtension.JointReading
import CombUnipotent.LeviExtension.JointSymbols

/-! # The source cycle of a Levi extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {H L : Type} [Group H] [Group L]
  {p : S.G × H →* L} {τ : L →* (E →L[ℂ] E)}

open Analysis.QuotientDual

variable {F : Layers S.V E} {V I : Type} [AddCommGroup V] [Module ℂ V]
  {P : Paths V H I} [Fintype I]

open Module MvPolynomial
attribute [local instance] jointModule joint_tower

open Cycle.Stabilizer.FamilyBounds Orbit

/-- Good filtration on the actual Levi representation. The first
component fixes the graded vector space. Both components determine
the polynomial action used to compute the support and the ranks. -/
structure ZeroSection (d : S.CoverData) (F : Layers S.V E)
    (B : Differential P (linearAction p τ)) : Prop where
  good : Layers.Good (S.native.paths d.finite) S.native.K.subtype (restriction p τ) F
  stable : ∀ U : Subgroup H, ∀ n, ∀ g : compactImage p U,
    ∀ x ∈ F.space n, τ g x ∈ F.space n
  exhausts : ∀ U : Subgroup H, ∀ x,
    FiniteOrbit (compactImage p U).subtype τ x ↔ ∃ n, x ∈ F.space n
  generated : Module.Finite (JointRing S.V V) F.Gr
  symbols : Represents F B (symbolAction V F)
  image : support (JointRing S.V V) F.Gr =
    primeOver (project S.V V) '' support (Poly S.V) F.Gr
  points : ∀ x y, pairPoint S.V V x y ∈ support (JointRing S.V V) F.Gr ↔
    y = 0 ∧ point x ∈ support (Poly S.V) F.Gr
  ranks : ∀ {xs : DualPart} (O : OrbitRanks S.V xs) (j : SYD.Point),
    jointMultiplicity S.V V F.Gr O j = Weak.multiplicity O F.Gr j
  reads : ∀ {xs : DualPart} (O : OrbitRanks S.V xs) (v : SYD.Cycle),
    jointReads S.V V F.Gr O v ↔ O.reads F.Gr v

/-- The second factor may act on the multiplicity spaces. No
semisimplicity or scalar action is assumed. Every compact subgroup
of the second factor and every family of derivatives works with
the same filtration. -/
theorem zero_section (a : CasselmanWallach d (restriction p τ)) :
    ∃ F, Invariant (restriction p τ) F ∧
      ∀ {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {P : Paths V H I}
      (B : Differential P (linearAction p τ)), ZeroSection d F B := by
  have := a.poly
  have := a.separated
  obtain ⟨F,hf,ht⟩ := good_filtration a
  have := hf.good
  refine ⟨F,ht,?_⟩
  intro V I _ _ _ P B
  exact ⟨hf,compact_preserves (d := d) hf ht,
    fun U x ↦ (finite_iff (d := d) hf ht U x).trans (hf.exhausts x),
    joint_finite S.V V F.Gr,represents (d := d) hf ht B,joint_support S.V V F.Gr,
    joint_point_iff S.V V F.Gr,fun O ↦ joint_multiplicity S.V V F.Gr O,
    fun O ↦ joint_reads_iff S.V V F.Gr O⟩

end BMSZ.Theory.LeviExtension
