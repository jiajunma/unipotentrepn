import CombUnipotent.Howe.FullCompact
import CombUnipotent.Howe.OneOutput

/-!
# Quotients of a twisted full row

The quotient map before a lift can be carried through the two
prescribed characters. Its lifted map on tensor classes is unchanged.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open Analysis (pureTensor)
open Analysis.SectionTen
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

theorem quotient_comp {G : Type} [Group G] {X Y Z : Action G}
    (q : X.Quotient Y) (r : Y.Quotient Z) : X.Quotient Z := by
  obtain ⟨f,hf,hs,ho⟩ := q
  obtain ⟨g,hg,ht,hu⟩ := r
  exact ⟨g.comp f,fun k x ↦ (congrArg g (hf k x)).trans (hg k (f x)),ht.comp hs,hu.comp ho⟩

variable {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X Y : Action (SourceGroup p).G} (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

include hf in
theorem intertwines_before (k : (SourceGroup p).G) (v : X.V) :
    f (inputAction p X k v) = inputAction p Y k (f v) := by
  change f ((pre p).val k • X.act k v) = (pre p).val k • Y.act k (f v)
  rw [map_smul,hf]

variable [PolynormableSpace ℂ X.V] [PolynormableSpace ℂ Y.V]

def calculationMap : (calculation p Q X).V →L[ℂ] (calculation p Q Y).V :=
  Q.fullMap f (intertwines_before p f hf)

theorem calculationMap_class (z : CompletedTensor X.V (Model Q.dim)) :
    calculationMap p Q f hf ((differences Q.ω (inputAction p X)).mkQ z) =
      (differences Q.ω (inputAction p Y)).mkQ (Q.tensorMap f z) := rfl

theorem calculationMap_equivariant :
    (calculation p Q X).Intertwines (calculation p Q Y) (calculationMap p Q f hf) := by
  intro g v
  let m := Q.fullMap f (intertwines_before p f hf)
  change m ((post p).val g • full Q.ω (inputAction p X) g v) =
    (post p).val g • full Q.ω (inputAction p Y) g (m v)
  erw [map_smul]
  exact congrArg ((post p).val g • ·) (Q.fullMap_equivariant f (intertwines_before p f hf) g v)

variable (a : CasselmanWallach Q.source (operators X))
include a

theorem calculation_quotient (q : X.Quotient Y) :
    (calculation p Q X).Quotient (calculation p Q Y) := by
  obtain ⟨u,h,hs,ho⟩ := q
  have : FirstCountableTopology X.V := a.count
  obtain ⟨hm,ht⟩ := Q.fullMap_open u (intertwines_before p u h) hs ho
  exact ⟨calculationMap p Q u h,calculationMap_equivariant p Q u h,ht,hm⟩

omit a in
theorem row_quotient (P : Choices) (q : (prior P p).Quotient Y) :
    (row_rep P p).Quotient (calculation p Q Y) := by
  have b := tail_smooth P p
  have := b.poly
  exact quotient_before (TypeAPacket.inverse (comparison P p Q b (tail_label P p)))
    (calculation_quotient p Q b q)

end BMSZ.Howe.SmoothTower
