import CombUnipotent.Theory.TypeAPacketScope

/-! # Putting the two realized wall models in the verified scope -/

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

/-- A nonempty half of the bad part excludes good parity. -/
theorem mixed_not_good (d : Split xs (required cv xs) g b) (hb : b ≠ []) :
    ¬ TypeA.Good cv xs := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil b hb
  intro h
  apply d.bad k hk
  apply h
  rw [← d.merge,(glRaw_perm g b).mem_iff]
  simp [hk]

namespace Place

/-- The original filtration, family and Cartan inputs are unchanged by
using the actual ordinary point as the target of the evaluation. -/
structure Counting (E : C.Place P) : Prop where
  filtration : P.model.Filtration
  families : P.model.FamiliesA
  cartans : P.Cartans

variable {D : LocalData}

theorem counting [hAFiltration : Fact (LocalData.AFiltrationOn D)]
    [hAFamilies : Fact (LocalData.AFamiliesOn D)]
    [hACartans : Fact (LocalData.ACartansOn D)] (E : C.Place P) (hP : A.Problem.unitary P ∈ D.typeA) :
    E.Counting :=
  ⟨hAFiltration.out _ hP,hAFamilies.out _ hP,
   hACartans.out _ hP⟩

theorem Counting.checked (c : E.Counting) (ht : TypeA.Good cv xs → E.problem.TopCells) :
    Checked (.unitary E.problem) :=
  ⟨E.r.translation E.labels,c.filtration,c.families,c.cartans,ht⟩

theorem Counting.register (c : E.Counting) (ht : TypeA.Good cv xs → E.problem.TopCells) :
    A.Problem.unitary E.problem ∈ (verified D).typeA :=
  Or.inr (c.checked ht)

/-- Read the wavefront of the original class at the wall. -/
def transport (E : C.Place P) (w : P.model.Witness) : C.Place P :=
  {E with wf := P.wf ∘ (E.index w).symm}

theorem aligned (E : C.Place P) (w : P.model.Witness) :
    (E.transport w).Aligned w := by
  intro x
  exact congrArg P.wf ((E.index w).symm_apply_apply x)

end Place

namespace Series
variable {S : Series E s} {D : LocalData}

/-- The residual top-cell theorem and Barbasch incidence on actual smooth
spaces, together with the ordinary counting inputs. -/
structure Geometric (S : Series E s) : Prop where
  counting : S.small.Counting
  cells : S.small.problem.TopCells
  support : S.Support

theorem geometric [hAFiltration : Fact (LocalData.AFiltrationOn D)]
    [hAFamilies : Fact (LocalData.AFamiliesOn D)]
    [hACartans : Fact (LocalData.ACartansOn D)] [hTopCells : Fact (LocalData.TopCellsOn D)] (hQ : A.Problem.unitary S.Q ∈ D.typeA)
    (w : S.Q.model.Witness) (hw : S.small.Aligned w) (h : S.Support) : S.Geometric :=
  ⟨S.small.counting hQ,S.small.cells w hw (hTopCells.out _ hQ s.required_good),h⟩

theorem Geometric.classification (h : S.Geometric) (c : E.Counting)
    (fit : b.sum ≤ min pq.1 pq.2) :
    ∃ a : C.data.Packet (cv,residual pq b.sum) g ≃ C.data.Packet (cv,pq) xs,
      ∀ v u, S.relates v u ↔ a v = u :=
  S.classify fit h.support (E.witness c.filtration c.families).some
    (S.small.witness h.counting.filtration h.counting.families).some
    c.cartans h.counting.cartans h.cells

def Geometric.registered (h : S.Geometric) (c : E.Counting) (hb : b ≠ [])
    (fit : b.sum ≤ min pq.1 pq.2) : Registered (verified D) C.data xs cv pq where
  J := S.reduction fit
  orbit := rfl
  cover := rfl
  signs := rfl
  reduction := Or.inr ⟨S.lands fit,S.barbasch fit h.support⟩
  full := c.register (fun hg ↦ (mixed_not_good s hb hg).elim)
  good := h.counting.register (fun _ ↦ h.cells)
  model := S.mixed fit

end Series
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
