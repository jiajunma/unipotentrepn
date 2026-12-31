import CombUnipotent.Theory.FineVoganScoped
import CombUnipotent.Theory.FineVoganCollision

/-! # Actual fine constituents distinguish paintings before irreducibility -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands FinePure
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {xs : DualPart} {s : Kind} {h : DualOrbit xs (root s)}
    {D : LocalData}
    [hSplitSeparation : Fact (LocalData.SplitSeparationOn D)] {P : WallProduct} {q : Standards P}
    {M J : Type} [Group M] {r : SmallStandards D q J M G}
    {T : Tower} {C : Charts T} {L : A.Linear} {b : BadModel D h L}

/-- A collision of fine constituents would already identify the two
GL paintings, before either parabolic series has been proved simple. -/
theorem Registered.unique (u : Registered C b r) (len : r.p.target.category.FiniteLength)
    {x y : A.Paint L.quaternionic (diagram L.rows L.sorted)} {i : P.U}
    (hx : ((u.split x).series.comparison len).carries i)
    (hy : ((u.split y).series.comparison len).carries i) : x = y := by
  have hs : (geometric u.split).Separates := hSplitSeparation.out _ u.triples
  rw [← principal_eq u.split] at hs
  apply (Equiv.cast b.source).injective
  exact recover (fun j ↦ (u.split j).series) hs (j := x) (k := y) (i := i)
    ⟨_,((u.split x).series.comparison len).principal,hx⟩
    ⟨_,((u.split y).series.comparison len).principal,hy⟩

namespace Collision

/-- The collision persists at the level of the actual compact types. -/
theorem same_type {A : CharacterSpace G} (t : Setup A rows .D) :
    fineType t valid first = fineType t valid second := by
  have he : slot valid first = slot valid second := Fin.ext (same_index.1.trans same_index.2.symm)
  rw [fineType,fineType,he]

end Collision

end BMSZ.Theory.FineVogan
