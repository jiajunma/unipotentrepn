import CombUnipotent.MYD.FixedAC

/-! # Proof-free input and printable witnesses for a fixed signature -/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs}

/-- Each cell, including every dot, with its zero-based row and column. -/
abbrev Painting := List ((ℕ × ℕ) × DRCSymbol)

private def coords (D : PaintedYoungDiagram) : List (ℕ × ℕ) :=
  ((D.shape.cells.map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

private theorem mem_coords (D : PaintedYoungDiagram) (c : ℕ × ℕ) :
    c ∈ coords D ↔ c ∈ D.shape.cells := by
  simp [coords,Finset.mem_sort]

def painting (D : PaintedYoungDiagram) : Painting :=
  (coords D).map fun c ↦ (c,D.paint c.1 c.2)

theorem painting_injective : Function.Injective painting := by
  intro P Q he
  have hs (D : PaintedYoungDiagram) : (painting D).map Prod.fst = coords D := by
    simp [painting,Function.comp_def]
  have h₁ : P.shape.cells = Q.shape.cells := by
    apply Finset.ext
    intro c
    rw [← mem_coords,← mem_coords,← hs,← hs,he]
  refine PaintedYoungDiagram.eq_on (YoungDiagram.ext h₁) ?_
  intro i j hij
  have hh : ((i,j),P.paint i j) ∈ painting P :=
    List.mem_map.mpr ⟨(i,j),(mem_coords _ _).mpr ((YoungDiagram.mem_cells _).mpr hij),rfl⟩
  rw [he] at hh
  obtain ⟨c,_,hc⟩ := List.mem_map.mp hh
  have hc' : c = (i,j) := congrArg Prod.fst hc
  subst c
  exact (congrArg Prod.snd hc).symm

/-- The type B terminal label and the determinant twist occupy separate fields. -/
structure Parameter where
  terminal : RootType
  left : Painting
  right : Painting
  selection : List ℕ
  twist : Fin 2
  deriving Repr, DecidableEq

def describe (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (a : Labels xs s z) :
    Parameter :=
  let p := (nodeEquiv h hr z a.1).val
  ⟨p.t.γ,painting p.t.P,painting p.t.Q,p.w.sort (· ≤ ·),a.2.castLE (twists_le xs s)⟩

theorem describe_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) : Function.Injective (describe (z := z) h hr) := by
  intro x y he
  simp only [describe,Parameter.mk.injEq] at he
  obtain ⟨hg,hp,hq,hw,ht⟩ := he
  exact Prod.ext ((nodeEquiv h hr z).injective (Subtype.ext (Node.ext
    (PBP.ext'' hg (painting_injective hp) (painting_injective hq))
    (by simpa only [Finset.sort_toFinset] using congrArg List.toFinset hw))))
    (Fin.ext (congrArg (@Fin.val 2) ht))

inductive Report where
  | invalid
  | injective
  | collision (a b : Parameter) (shared : ACResult)
  deriving Repr, DecidableEq

private instance inputDecidable (xs : DualPart) (γ : RootType) : Decidable (OrbitInput xs γ) :=
  decidable_of_iff (xs.SortedGE ∧ (∀ x ∈ xs, 0 < x) ∧
    (∀ x ∈ xs, 0 < x → x % 2 = (oddRows γ).toNat) ∧
    (γ = .C → xs.length % 2 = 1) ∧ (γ = .D → xs.length % 2 = 0))
    ⟨fun ⟨a,b,c,d,e⟩ ↦ ⟨a,b,c,d,e⟩,fun h ↦ ⟨h.sorted,h.positive,h.parity,h.length_C,h.length_D⟩⟩

/-- No proof arguments are required. Only nonordinary types or invalid good-parity
partitions are rejected. All ordered signatures are tested, including empty fibres. -/
def run (xs : DualPart) (s : Kind) (z : Signs) : Report :=
  if h : OrbitInput xs (root s) then
    if hr : quaternionic s = false then
      match collision? h hr z with
      | none => .injective
      | some (a,b) => .collision (describe h hr a) (describe h hr b) (terms h hr a)
    else .invalid
  else .invalid

theorem run_invalid_iff (xs : DualPart) (s : Kind) (z : Signs) :
    run xs s z = .invalid ↔ ¬(OrbitInput xs (root s) ∧ quaternionic s = false) := by
  unfold run
  split
  · next h =>
    split
    · next hr => cases collision? h hr z <;> simp [h,hr]
    · next hr => simp [hr]
  · next h => simp [h]

theorem run_injective_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) : run xs s z = .injective ↔ Function.Injective (ordinaryCycle h hr z) := by
  rw [run,dite_eq_left h,dite_eq_left hr,← collision?_eq_none_iff]
  cases collision? h hr z <;> simp

/-- Both displayed parameters recover genuine distinct labels. The shared list represents
the actual marked cycle of each label, irrespective of the two original orders. -/
theorem run_collision (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    {A B : Parameter} {L : ACResult} (he : run xs s z = .collision A B L) :
    A ≠ B ∧ ∃ a b : Labels xs s z, a ≠ b ∧ describe h hr a = A ∧ describe h hr b = B ∧
      ordinaryCycle h hr z a = L.realize ∧ ordinaryCycle h hr z b = L.realize := by
  rw [run,dite_eq_left h,dite_eq_left hr] at he
  cases hc : collision? h hr z with
  | none => rw [hc] at he; contradiction
  | some p =>
    obtain ⟨a,b⟩ := p
    rw [hc] at he
    cases he
    obtain ⟨hn,hu⟩ := of_collision? h hr hc
    exact ⟨fun e ↦ hn (describe_injective h hr z e),a,b,hn,rfl,rfl,rfl,hu.symm⟩

theorem run_collision_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    (∃ A B L, run xs s z = .collision A B L) ↔ ¬Function.Injective (ordinaryCycle h hr z) := by
  rw [← run_injective_iff]
  have hn := mt (run_invalid_iff xs s z).mp (not_not.mpr ⟨h,hr⟩)
  cases he : run xs s z with
  | invalid => exact (hn he).elim
  | injective => simp
  | collision a b L => exact iff_of_true ⟨a,b,L,rfl⟩ (by simp)

end BMSZ.Construction.FixedAC
