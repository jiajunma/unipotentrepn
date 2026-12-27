import CombUnipotent.Cartans.FamilyRows

/-! # Invariance of the actual signed point comparisons under a change of coordinates -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

variable {G H I J : Type} [Group G] [Group H] {j : G → H}
  {U : I → Row G} {V : J → Row G} {R : Row H}

namespace RowChange
variable {A B : Row G} (E : RowChange id A B)

def points : A.line.Points ≃ B.line.Points :=
  let f : A.line.Points ≃ (Σ _ : Unit, A.line.Points) :=
    ⟨fun x ↦ ⟨(),x⟩,fun y ↦ y.2,fun _ ↦ rfl,fun _ ↦ rfl⟩
  f.trans E.one.matching.equiv

theorem move (x : A.line.Points) (g : G) :
    E.points (A.line.move (A.incl g) x) = B.line.move (B.incl g) (E.points x) :=
  E.one.matching.action () x g

theorem weight (x : A.line.Points) (g : G) :
    A.line.weight x (A.incl g) = B.line.weight (E.points x) (B.incl g) :=
  E.one.matching.local_eq () x g

end RowChange

/-- Relabel the whole source fibre. A change of representative may
conjugate the stabilizer separately on each of its components. -/
def CosetMatch.relabel (D : CosetMatch j V R) (π : I ≃ J)
    (E : ∀ i, RowChange id (U i) (V (π i))) : CosetMatch j U R where
  equiv := (Equiv.sigmaCongr π fun i ↦ (E i).points).trans D.equiv
  action i x g := by
    change D.equiv ⟨π i,(E i).points ((U i).line.move ((U i).incl g) x)⟩ = _
    rw [(E i).move]
    exact D.action (π i) ((E i).points x) g
  sign i x g a b ha hb := by
    rw [← (U i).line.weight_fixed ha,← R.line.weight_fixed hb]
    exact ((E i).weight x g).trans (D.local_eq (π i) ((E i).points x) g)

theorem Matched.relabel {S : Option (Row H)} (h : Matched j V S) (π : I ≃ J)
    (E : ∀ i, RowChange id (U i) (V (π i))) : Matched j U S := by
  cases S with
  | none =>
    have he : IsEmpty J := h
    exact (show IsEmpty I from ⟨fun i ↦ he.false (π i)⟩)
  | some R =>
    obtain ⟨D⟩ := h
    exact ⟨D.relabel π E⟩

end BMSZ.Counting.Cartans
