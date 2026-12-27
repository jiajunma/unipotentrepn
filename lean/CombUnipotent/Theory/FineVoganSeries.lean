import CombUnipotent.Theory.FineVoganSystem
import CombUnipotent.Theory.PrincipalSplit

/-! # The full principal series at the actual painting parameters -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit
variable {G I J : Type} [Group G] {A : CharacterSpace G} {s : Kind} {xs : DualPart}
    {b : A.Block I} {r : FineExterior.Family A} {D : LocalData}
    {h : DualOrbit xs (root s)} {a : J → Bad.PAP (badDiagram h) s} {X : J → Action G}
    (d : ∀ j, SplitSeries D b r h (a j) (X j))

/-- Only the geometric full series associated to the given paintings. -/
def principal : SplitVogan.System s (nb xs s) :=
  system s r (splitParam h ∘ a) (fun j ↦ (d j).full)

def label : I → (cartan s (nb xs s)).target :=
  view s r b (splitParam h ∘ a) (fun j ↦ (d j).full)

/-- A single label works for every full series and every filtration. -/
theorem vogan (sep : (principal d).Separates) (j : J) :
    (d j).Vogan (cartan s (nb xs s)) (label d) := by
  intro w hw i hi hp
  exact view_eq (b := b) (a := j) (i := i) (p := splitParam h ∘ a)
    (F := fun j ↦ (d j).full) sep (fun j ↦ (d j).picture) ⟨w,hw,hi,hp⟩

/-- Independence of the parameter follows before proving irreducibility
or choosing any labels on the rest of the block. -/
theorem recover (sep : (principal d).Separates) {j k : J} {i : I}
    (hj : Occurs r b (fun j ↦ (d j).full) j i)
    (hk : Occurs r b (fun j ↦ (d j).full) k i) : a j = a k := by
  obtain ⟨w,hw,hi,hp⟩ := hj
  obtain ⟨w',hw',hi',hp'⟩ := hk
  exact SplitX.parameter_injective h (SplitVogan.injective s _
    ((vogan d sep j w hw i hi hp).symm.trans (vogan d sep k w' hw' i hi' hp')))

end BMSZ.Theory.FineVogan
