import CombUnipotent.AC.QuotientLoss

/-! # The geometric upper bound through two surjective morphisms -/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

namespace Bundles
open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
variable
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]


variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)

/-- A single positive orbit map works for every bounded source and
for every pair of projections out of its full algebraic lift.
Only symbol support, not a converse PBW implication, is asserted. -/
def QuotientComparison (xs : DualPart) : Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  ∃ L : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs, Geometric s t ys xs L hs ht ∧
    ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
      M.bounded ys → ∃ T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧
        (∀ U : HC.Filtration T, U.Supported xs) ∧
        ∀ (Y J : Type) [AddCommGroup Y] [Module ℂ Y] [AddCommGroup J] [Module ℂ J]
          (S : HC t Y) (I : HC t J) (p : HC.Projection T S) (q : HC.Projection S I),
          S.FiniteLength ∧ I.FiniteLength ∧ (HC.sub p.respects.ker).FiniteLength ∧
          (HC.sub q.respects.ker).FiniteLength ∧
          ∀ (F : HC.Filtration M) (U : HC.Filtration T) (A : HC.Filtration S)
            (B : HC.Filtration I) (K : HC.Filtration (HC.sub p.respects.ker))
            (N : HC.Filtration (HC.sub q.respects.ker)),
            Measurements Z hs ht M T p q F U A B K N xs L

theorem quotient_comparison
    (hv : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty) :
    QuotientComparison Z hs ht xs := by
  obtain ⟨L,⟨hl,hL⟩,_⟩ := Joint.positive_map hs ht (Z.polar h hx) Z.actions
  refine ⟨_,geometric hs ht L hl hL,?_⟩
  intro X _ _ M hm hp
  obtain ⟨T,hr,hT⟩ := Z.algebraic_length hs ht hv X M hm
  refine ⟨T,hr,hT,?_,?_⟩
  · intro U
    obtain ⟨F⟩ := HC.filtration_nonempty hm
    exact (arbitrary_upper Z hs ht hL h hx M T hr F.good F.agrees U.good U.agrees
      (F.supported_of_bounded hp)).2.2.1
  · intro Y J _ _ _ _ S I p q
    obtain ⟨hk,ha⟩ := p.length hT
    obtain ⟨hn,hb⟩ := q.length ha
    refine ⟨ha,hb,hk,hn,?_⟩
    intro F U A B K N
    exact measurements Z hs ht M T p q F U A B K N hr hL h hx (F.supported_of_bounded hp)

end Bundles

end BMSZ.AC
