import CombUnipotent.Theory.OrthogonalCartanStage
import CombUnipotent.Theory.OrthogonalCartanShift

/-! # The remaining fine constituent theorem for the ordinary split rows -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open Analysis (Kind)
open Orbit Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted)
open FinePure (Setup Split)
open FineVogan (geometric fineType)

variable {T : Tower} {C : Charts T} {S : Stage} {xs : DualPart} {s : Kind}
    (v : Position C S (Langlands.BadGroup.kind s) (Langlands.BadGroup.sign xs s))
    (d : S.toClassicalGroup.CoverData) (hs : s = .B ∨ s = .C ∨ s = .D)

variable {D : LocalData} {I J : Type} {A : CharacterSpace (Orthogonal.SpecialGroup S)}
    {b : A.Block I} {c : CharacterSpace.Block.Chart b}
    {h : DualOrbit xs (root s)} {a : J → Bad.PAP (badDiagram h) s}
    {X : J → Action (Orthogonal.SpecialGroup S)}
    {reg : ∀ Y ∈ A.cw, FineExterior.Regular (restricted S.toClassicalGroup).compact.subtype Y}
    (z : ∀ i, Split (Setup.ordinary v hs A reg) c h (a i) (X i))

/-- Conjugacy of the restricted principal characters, conditional on
the *same* fine constituent occurring in both full principal series. -/
def Separates : Prop :=
  ∀ i j, fineType (Setup.ordinary v hs A reg) h (a i) =
      fineType (Setup.ordinary v hs A reg) h (a j) →
    ∀ Y : Action (Orthogonal.SpecialGroup S), Y.Simple →
      SplitVogan.Subquotient Y (z i).full → SplitVogan.Subquotient Y (z j).full →
      Nontrivial (FineExterior.Hom (Setup.ordinary v hs A reg).family.incl
        (fineType (Setup.ordinary v hs A reg) h (a i)) Y) →
      RealConjugate d (linear v hs) (basis v hs) (stageCharacter v d hs h (a i))
        (stageCharacter v d hs h (a j))

theorem separation_iff : (geometric z).Separates ↔ Separates v d hs z := by
  constructor
  · intro p i j ht Y hy hi hj hm
    apply (conjugate d (linear v hs) (basis v hs) (FinePure.order xs s) h (a i) hs (a j)).mpr
    exact p (SplitVogan.continuous _) (SplitVogan.continuous _) ⟨i,rfl⟩
      ⟨j,by rw [ht]; rfl⟩ Y hy hi hj hm
  · rintro p χ ψ U V L _ _ ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hi |>.imp_right (fun q ↦ Prod.mk.inj q)
    obtain ⟨rfl,rfl,ht⟩ := Prod.mk.inj hj |>.imp_right (fun q ↦ Prod.mk.inj q)
    intro Y hy hU hV hm
    exact (conjugate d (linear v hs) (basis v hs) (FinePure.order xs s) h (a i) hs (a j)).mp
      (p i j ht Y hy hU hV hm)

theorem vogan (p : Separates v d hs z) (i : J) :
    (z i).series.Vogan (SplitVogan.cartan s (nb xs s)) (FineVogan.geometricLabel z) :=
  FineVogan.geometric_vogan z ((separation_iff v d hs z).mpr p) i

theorem registered
    [hSplitSeparation : Fact (LocalData.SplitSeparationOn D)] (hr : geometric z ∈ D.splitModels _ _) :
    Separates v d hs z :=
  (separation_iff v d hs z).mp (hSplitSeparation.out _ hr)

end BMSZ.Theory.OrthogonalCartan
