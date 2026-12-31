import CombUnipotent.Theory.GoodUnitaryPacket

/-! # Unitarity independent of the recursion in Construction, §12.2 -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open TypeA UnitaryFock UnitaryLift

variable {C : Data} {J : A.Reduction} {xs : DualPart} {cv : Bool} {pq : Signs}
  (H : ∀ (t : PUP) (x : C.Packet t.group t.shape.colLens),
    Unitarizable (C.M.rep t.group x.val))

include H

/-- An index suffices to specialize the classical theorem cited on p. 90.
No representation is constructed from this index. -/
theorem of_positive (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k) (hg : TypeA.Good cv xs)
    (hn : 0 < unitaryCount cv xs pq) :
    ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) := by
  rw [← (thm_12_5_indices hs hp hg pq).2] at hn
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp hn).1
  let t := pupFixed hs hp hg pq u
  have he : t.group = (cv,pq) := Prod.ext rfl u.property
  have hl : t.shape.colLens = xs := YoungDiagram.colLens_ofColLens hp
  have h := H t
  rw [he,hl] at h
  exact h

/-- Only surjectivity of normalized induction is needed for unitarity. -/
theorem Mixed.direct (M : Mixed C J) (hn : 0 < unitaryCount J.cv J.xs J.pq)
    (onto : ∀ u, ∃ v, J.relates v u) (x : C.Packet (larger J) J.xs) :
    Unitarizable (C.M.rep (larger J) x.val) := by
  rw [eq_7_15 J.hs J.s J.fits.1 J.fits.2] at hn
  have hu := of_positive H J.s.sortedG J.good.positive J.s.required_good hn
  obtain ⟨u,rfl⟩ := M.large.surjective x
  obtain ⟨v,hv⟩ := onto u
  exact (M.induction v u hv).unitarizable (gl_unitary M.fromTrivial)
    (hu (Equiv.cast M.same v)) (M.large u).prop.1.2

/-- The implication from the counting and parabolic induction results to
Theorem 2.1 uses no assumptions about a theta lift or its parametrization. -/
theorem direct (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k)
    (positive : Nonempty (C.Packet (cv,pq) xs) → 0 < unitaryCount cv xs pq)
    (models : ∀ g b, Split xs (required cv xs) g b → b ≠ [] →
      b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
      ∃ J : A.Reduction, J.xs = xs ∧ J.cv = cv ∧ J.pq = pq ∧
        Nonempty (Mixed C J) ∧ ∀ u, ∃ v, J.relates v u)
    (x : C.Packet (cv,pq) xs) : Unitarizable (C.M.rep (cv,pq) x.val) := by
  have hn := positive ⟨x⟩
  by_cases hg : TypeA.Good cv xs
  · exact of_positive H hs hp hg hn x
  obtain ⟨hp',_,hl⟩ := (unitaryCount_positive_iff hs cv pq).mp hn
  have s := hp'.split hs
  have hb : halfOther xs (required cv xs) ≠ [] := by
    intro he
    apply hg
    intro k hk
    apply s.good k
    have hk' := (glRaw_perm _ _).mem_iff.mp (s.merge.symm ▸ hk : k ∈ glRaw _ _)
    simpa [he] using hk'
  obtain ⟨J,ho,hc,hz,⟨M⟩,onto⟩ := models _ _ s hb hl
  subst xs cv pq
  exact M.direct H hn onto x

omit H in
/-- Specialization requiring only the packet identification as an
equivalence. No registration of the oscillator system is needed. -/
theorem independent {D : LocalData} [hUnitaryPrimitive : Fact (LocalData.UnitaryPrimitiveOn D)]
    [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
    [hATranslation : Fact (LocalData.ATranslationOn D)]
    [hAFiltration : Fact (LocalData.AFiltrationOn D)]
    [hAFamilies : Fact (LocalData.AFamiliesOn D)]
    [hACartans : Fact (LocalData.ACartansOn D)] [hTopCells : Fact (LocalData.TopCellsOn D)]
    [hLands : Fact (LocalData.LandsOn D)] [hBarbasch : Fact (LocalData.BarbaschOn D)] {hs : xs.SortedGE}
    {P : A.Unitary hs cv pq} (hc : C ∈ D.unitaryLifts)
    (hP : A.Problem.unitary P ∈ D.typeA) (e : P.model.U ≃ C.Packet (cv,pq) xs)
    (models : ∀ g b, Split xs (required cv xs) g b → b ≠ [] →
      b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
      Nonempty (Registered D C xs cv pq))
    (x : C.Packet (cv,pq) xs) : Unitarizable (C.M.rep (cv,pq) x.val) := by
  apply direct (UnitaryLift.Data.classical_of_models (hUnitaryPrimitive.out _ hc) (hUnitaryFair.out _ (Or.inl hc))).goodUnitary hs P.positive _ _ x
  · rintro ⟨y⟩
    rw [← A.Unitary.count_eq hP]
    let : Nonempty P.model.U := ⟨e.symm y⟩
    exact Nat.card_pos
  · intro g b s hb hl
    obtain ⟨B⟩ := models g b s hb hl
    obtain ⟨f,hf⟩ := A.Reduction.thm_2_16 B.reduction B.full B.good
    exact ⟨B.J,B.orbit,B.cover,B.signs,⟨B.model⟩,fun u ↦
      ⟨f.symm u,(hf _ _).mpr (f.apply_symm_apply u)⟩⟩

end BMSZ.Theory.GoodUnitary
