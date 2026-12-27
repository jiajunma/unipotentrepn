import CombUnipotent.Theory.GoodSingletonDifferential

/-! # The full theta step at the singleton partition -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

variable {S A : Stage} {x : ℕ} {X : Smooth A} {Y : Smooth S}
  {xs : DualPart} {p : Paint (x :: xs)}

/-- The unique nonempty descent below the large-dimension threshold.
Both twists are trivial. There is no metaplectic normalization to
choose in either possible row. -/
def step (h : Successor S A x) (hn : S.sig.dim ≤ 1) (hs : S.linear)
    (L : Line Y) (X : Smooth A) : Theta S X x := by
  obtain ⟨hk,hz,_⟩ := h.small hn
  have ne : S.sig.kind ≠ .M := by rcases hk with e|e <;> rw [e] <;> decide
  have := Stage.trivial hz (hs ne)
  exact {
    descent := h
    before := UnitaryCharacter.trivial _
    after := UnitaryCharacter.trivial _
    before_sq := fun _ ↦ one_mul _
    after_sq := fun _ ↦ one_mul _
    before_mp := fun _ ↦ rfl
    after_mp := fun _ ↦ rfl
    l := 0
    Ω := oscillator _
    pair := pair h hn
    normalized := fun e ↦ False.elim (ne e)
    d := _
    compat := compatible L _ }

variable {T : Tower} {C : Charts T} {V : Atlas T} {s : Kind} {z : Signs}

theorem tiny (a : SmoothCategory V C) (u : Position C S s z)
    (hs : p.Realizes S) (ha : p.tail.Realizes A) (hn : S.sig.dim ≤ 1)
    (h : S.toClassicalGroup.CoverData) (X : Smooth A) : Nonempty (Theta S X x) := by
  obtain ⟨Y,L,_⟩ := GoodParameter.line a u (UnitaryCharacter.trivial S.G)
  exact ⟨step (hs.successor ha) hn h.linear L X⟩

end BMSZ.Theory.GoodSingleton
