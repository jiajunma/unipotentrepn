import CombUnipotent.Theory.GenuineCartanReal
import CombUnipotent.Theory.GenuineCartanRefined
import CombUnipotent.Theory.FineVoganRegistration

/-! # The exact representation-theoretic input for the metaplectic row -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open Orbit Analysis.SectionTen.InductionStep
open FineMatrix.Native (full character)
open FinePure (Setup Split)
open FineVogan (geometric fineType)
variable {T : Tower} {C : Charts T} {S : Stage} {xs : DualPart}
    (v : Position C S .M (Langlands.BadGroup.sign xs .M))
    (d : S.toClassicalGroup.CoverData)
    (u : (full S.toClassicalGroup).Lift (Setup.positiveFrame v) (FinePure.order xs .M)
      (character S.toClassicalGroup d))

def basis : Basis (Setup.positiveFrame v) :=
  Basis.native S.toClassicalGroup v.kind
    (Setup.signature (s := .M) v).1 (Setup.signature (s := .M) v).2

variable {D : LocalData} {I J : Type} {A : CharacterSpace S.G}
    {b : A.Block I} {c : CharacterSpace.Block.Chart b}
    {h : DualOrbit xs (root .M)} {a : J → Bad.PAP (badDiagram h) .M} {X : J → Action S.G}
    {reg : ∀ Y ∈ A.cw, FineExterior.Regular (full S.toClassicalGroup).compact.subtype Y}
    (z : ∀ i, Split (Setup.cover v d u A reg) c h (a i) (X i))

/-- Separation stated on the actual characters of the covered Cartan,
using conjugation in the full real group of the given stage. -/
def Separates : Prop :=
  ∀ i j, fineType (Setup.cover v d u A reg) h (a i) = fineType (Setup.cover v d u A reg) h (a j) →
    ∀ Y : Action S.G, Y.Simple →
      SplitVogan.Subquotient Y (z i).full → SplitVogan.Subquotient Y (z j).full →
      Nontrivial (FineExterior.Hom (Setup.cover v d u A reg).family.incl
        (fineType (Setup.cover v d u A reg) h (a i)) Y) →
      (model d v.kind (basis v) u).RealConjugate (inducing d v.kind (basis v) u h (a i))
        (inducing d v.kind (basis v) u h (a j))

/-- The local statement with the fixed twist removed is equivalent to
the statement about the genuine characters and the actual normalizer. -/
theorem separation_iff : (geometric z).Separates ↔ Separates v d u z := by
  constructor
  · intro hs i j ht Y hy hi hj hm
    rw [Presentation.compact_iff]
    apply (conjugate d v.kind (basis v) u h (a i) (a j)).mpr
    exact hs (SplitVogan.continuous _) (SplitVogan.continuous _) ⟨i,rfl⟩
      ⟨j,by rw [ht]; rfl⟩ Y hy hi hj hm
  · rintro hs χ ψ U V L _ _ ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hi |>.imp_right (fun p ↦ Prod.mk.inj p)
    obtain ⟨rfl,rfl,ht⟩ := Prod.mk.inj hj |>.imp_right (fun p ↦ Prod.mk.inj p)
    intro Y hy hU hV hm
    have he := hs i j ht Y hy hU hV hm
    rw [Presentation.compact_iff] at he
    exact (conjugate d v.kind (basis v) u h (a i) (a j)).mp he

theorem vogan (hs : Separates v d u z) (i : J) :
    (z i).series.Vogan (SplitVogan.cartan .M (nb xs .M)) (FineVogan.geometricLabel z) :=
  FineVogan.geometric_vogan z ((separation_iff v d u z).mpr hs) i

/-- Conversely a registration in the existing class already gives
the formulation on the actual genuine characters. -/
theorem registered
    [hSplitSeparation : Fact (LocalData.SplitSeparationOn D)] (hr : geometric z ∈ D.splitModels _ _) :
    Separates v d u z :=
  (separation_iff v d u z).mp (hSplitSeparation.out _ hr)

/-- The real Weyl orbit of the genuine character determines the painting. -/
theorem painting (h : DualOrbit xs (root .M)) (a b : Bad.PAP (badDiagram h) .M) :
    (model d v.kind (basis v) u).RealConjugate (inducing d v.kind (basis v) u h a)
      (inducing d v.kind (basis v) u h b) ↔ a = b :=
  ((model d v.kind (basis v) u).compact_iff _ _).trans (orbit_iff d v.kind (basis v) u h a b)

end BMSZ.Theory.GenuineCartan
