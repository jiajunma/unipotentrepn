import CombUnipotent.Theory.TypeAPacketSeries

/-! # Counting Theorem 2.16 for the actual smooth induction relation -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift InducedUnitary GoodUnitary

namespace UnitaryFamily
variable {C : UnitaryFamily} {xs g b : DualPart} {hs : xs.SortedGE}
  {cv : Bool} {pq : Signs} {P : A.Unitary hs cv pq}
  {E : C.Place P} {s : Split xs (required cv xs) g b}

namespace Series
variable (S : Series E s) (fit : b.sum ≤ min pq.1 pq.2)

/-- The two sides now have the actual packet types. The relation records
an isomorphism of smooth actions with an induced space. -/
abbrev reduction : A.Reduction where
  xs := xs
  g := g
  b := b
  hs := hs
  cv := cv
  pq := pq
  s := s
  fits := le_min_iff.mp fit
  full := E.problem
  good := S.small.problem
  relates := S.relates

theorem lands : (S.reduction fit).Lands := by
  intro v
  obtain ⟨u,hu⟩ := S.exists_match v
  exact ⟨u,hu,fun _ hw ↦ S.unique v hw hu⟩

/-- The ordinary wavefront input on the induced space. It is sufficient
to have incidence for every top orbit, with no multiplicity formula. -/
structure Support : Prop where
  invariant : ∀ {X Y : Action (C.M.G (cv,pq))}, Action.Match X Y → E.top X = E.top Y
  nonempty : ∀ v, (E.top (S.induced v)).Nonempty
  incidence : ∀ v o, S.small.wf v = S.Q.cl o →
    ∀ F ∈ E.top (S.induced v), TypeA.Induction.Occurs b o.val.val F

theorem barbasch (h : S.Support) : (S.reduction fit).Barbasch := by
  rintro v u ⟨m⟩
  have he : (S.reduction fit).full.topWF u = E.top (S.induced v) := h.invariant m
  rw [he]
  exact ⟨h.nonempty v,h.incidence v⟩

def mixed : Mixed C.data (S.reduction fit) where
  same := rfl
  large := Equiv.refl _
  linear := S.smooth.linear
  fromTrivial := S.smooth.fromTrivial
  induction v _ hu := S.normalized v hu

include fit in
theorem classify (h : S.Support)
    (w : E.problem.model.Witness) (y : S.small.problem.model.Witness)
    (hf : P.Cartans) (hg : S.Q.Cartans) (ht : S.small.problem.TopCells) :
    ∃ a : C.data.Packet (cv,residual pq b.sum) g ≃ C.data.Packet (cv,pq) xs,
      ∀ v u, S.relates v u ↔ a v = u :=
  (S.reduction fit).classify w y hf hg ht (S.lands fit) (S.barbasch fit h)

end Series
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
