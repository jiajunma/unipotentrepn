import CombUnipotent.Theory.TypeAPacketSupport

/-! # Unitarity with input only at the given orbit and real form -/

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

open GoodUnitary.Fair
variable {F : Derived}

/-- A single column construction on a good-parity real form.
The auxiliary PUP only records the group and shape. -/
def ColumnInput (C : UnitaryFamily) (F : Derived) (cv : Bool) (xs : DualPart) (pq : Signs) : Prop :=
  ∃ t : PUP, t.group = (cv,pq) ∧ t.shape.colLens = xs ∧ Nonempty (Columns C F t)

theorem columnInput (hs : xs.SortedGE) (hp : ∀ i ∈ xs, 0 < i) (hg : TypeA.Good cv xs)
    (hn : 0 < unitaryCount cv xs pq)
    (h : ∀ t : PUP, t.group = (cv,pq) → t.shape.colLens = xs → Nonempty (Columns C F t)) :
    ColumnInput C F cv xs pq := by
  rw [← (thm_12_5_indices hs hp hg pq).2] at hn
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp hn).1
  let t := pupFixed hs hp hg pq u
  have he : t.group = (cv,pq) := Prod.ext rfl u.property
  have hl : t.shape.colLens = xs := YoungDiagram.colLens_ofColLens hp
  exact ⟨t,he,hl,h t he hl⟩

theorem ColumnInput.form (h : ColumnInput C F cv xs pq) (hv : Vogan F) :
    ∀ x : C.data.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) := by
  obtain ⟨t,he,hl,⟨B⟩⟩ := h
  have hy := B.form hv
  rw [he,hl] at hy
  exact hy

theorem Series.Geometric.form {S : Series E s} (k : S.Geometric) (c : E.Counting)
    (fit : b.sum ≤ min pq.1 pq.2) (hv : Vogan F)
    (h : ColumnInput C F cv g (residual pq b.sum))
    (x : C.data.Packet (cv,pq) xs) : Unitarizable (C.M.rep (cv,pq) x.val) := by
  obtain ⟨a,ha⟩ := k.classification c fit
  let y := a.symm x
  have hr : S.relates y x := (ha y x).mpr (a.apply_symm_apply x)
  exact (S.normalized y hr).unitarizable (gl_unitary S.smooth.fromTrivial)
    (h.form hv y) x.property.1.2

/-- An empty packet requires no geometric construction. For a nonempty
packet only the relevant residual group needs the column input. -/
structure AtSignature (E : C.Place P) (F : Derived) : Prop where
  good : TypeA.Good cv xs → 0 < unitaryCount cv xs pq → ColumnInput C F cv xs pq
  mixed : ∀ g b (s : Split xs (required cv xs) g b), b ≠ [] →
    b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
    (∃ S : Series E s, S.Geometric) ∧ ColumnInput C F cv g (residual pq b.sum)

namespace AtSignature
variable (k : AtSignature E F) (hv : Vogan F) (c : E.Counting)
include k hv c

theorem positive (x : C.data.Packet (cv,pq) xs) :
    Unitarizable (C.M.rep (cv,pq) x.val) := by
  have hn := c.positive.mp ⟨x⟩
  by_cases hg : TypeA.Good cv xs
  · exact (k.good hg hn).form hv x
  obtain ⟨hpair,_,hl⟩ := (unitaryCount_positive_iff hs cv pq).mp hn
  have d := hpair.split hs
  have hb : halfOther xs (required cv xs) ≠ [] := by
    intro he
    apply hg
    intro i hi
    apply d.good
    rw [← d.merge,(glRaw_perm _ _).mem_iff,he] at hi
    simpa using hi
  obtain ⟨⟨S,hS⟩,hc⟩ := k.mixed _ _ d hb hl
  exact hS.form c (le_trans (Nat.le_add_right _ _) hl) hv hc x

theorem count_and_form :
    Nat.card (C.Packet (cv,pq) xs) = unitaryCount cv xs pq ∧
      ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) :=
  ⟨(Nat.card_congr (C.classes _ _)).trans (E.count c.filtration c.families c.cartans),
    fun x ↦ k.positive hv c (C.classes _ _ x)⟩

theorem action_form (a : (C.frame (cv,pq)).Atlas (C.M.rep (cv,pq)))
    (d : (C.frame (cv,pq)).Differentiated) {X : Action (C.M.G (cv,pq))}
    (hx : X ∈ (C.frame (cv,pq)).cw) (hi : X.Simple)
    (hz : cv = true → ∀ v,
      X.act ((C.coordinates (cv,pq)).symm (signPoint cv pq)) v = -v)
    (q : (C.frame (cv,pq)).Regular X)
    (hk : ∀ r ∈ (C.frame (cv,pq)).ideal xs, ∀ v, q.d r v = 0) : Unitarizable X :=
  a.unitarizable d ⟨⟨hx,(genuine_test (C.coordinates (cv,pq)) X).mpr hz,hi⟩,q,hk⟩
    (k.count_and_form hv c).2

end AtSignature
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
