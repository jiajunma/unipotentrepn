import CombUnipotent.MYD.ChoiceDecode
import CombUnipotent.MYD.FixedACBalanced

/-!
# Disjoint marked supports at one painting

All choices have the same unmarked terms. A common marked term
identifies its unique source in the empty selection, and decoding
that source and the common term recovers both choices.
-/

namespace DualPart.Choice
open BMSZ.Orbit

variable {dp : DualPart} {γ : RootType} {τ : PBP} {w v : PPSet} {e f : Fin 2}
  {E F : ILS} {x : ILS.MarkedPoint}

/-- A nontrivial determinant bit is available exactly for the full
orthogonal label, except in dimension zero. -/
def Allowed (dp : DualPart) (γ : RootType) (e : Fin 2) : Prop :=
  e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []

theorem onList_cycle (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) (e : Fin 2) :
    (τ.cycle w).pre e = onList γ w e (τ.cycle ∅) :=
  pre_eq h ht e

theorem source_of_mem (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ)
    (hx : x ∈ (ACResult.realize ((τ.cycle w).pre e)).support) :
    ∃ a ∈ τ.cycle ∅, (transform γ w e a.2).marked = x := by
  have hc := ACResult.UnitCoeffs.pre (τ.cycle_multiplicity w).1 e
  obtain ⟨r,hr,hx⟩ := (ACResult.mem_realize hc x).mp hx
  rw [onList_cycle h ht e] at hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact ⟨a,ha,hx⟩

theorem same_source {a b : ℤ × ILS} (ha : a ∈ τ.cycle ∅) (hb : b ∈ τ.cycle ∅)
    (he : (transform γ w e a.2).marked = (transform γ v f b.2).marked) :
    a.2.marked = b.2.marked := by
  have hu := τ.cycle_multiplicity ∅
  apply ACResult.support_inj hu
    ((ACResult.mem_realize hu.1 _).mpr ⟨a,ha,rfl⟩)
    ((ACResult.mem_realize hu.1 _).mpr ⟨b,hb,rfl⟩)
  rw [ILS.forget_marked,ILS.forget_marked]
  have hh := ILS.signed_of_marked he
  funext i
  simpa only [ILS.signedRows,transform_unmark] using congrFun hh i

theorem recover (h : OrbitInput dp γ)
    (ht : (τ,w) ∈ extended dp γ) (hu : (τ,v) ∈ extended dp γ)
    (he : Allowed dp γ e) (hf : Allowed dp γ f)
    (hx : x ∈ (ACResult.realize ((τ.cycle w).pre e)).support)
    (hy : x ∈ (ACResult.realize ((τ.cycle v).pre f)).support) :
    (w,e) = (v,f) := by
  obtain ⟨a,ha,h₁⟩ := source_of_mem h ht hx
  obtain ⟨b,hb,h₂⟩ := source_of_mem h hu hy
  have hm := h₁.trans h₂.symm
  have h0 := selection_change ht (Finset.empty_subset _)
  have hd := decode_congr dp γ (same_source ha hb hm) hm
  rwa [decode_transform h (cycle_diagram h h0 ha) (selection_subset ht) he,
    decode_transform h (cycle_diagram h h0 hb) (selection_subset hu) hf] at hd

theorem support_nonempty (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) (e : Fin 2) :
    (ACResult.realize ((τ.cycle w).pre e)).support.Nonempty := by
  apply Finsupp.support_nonempty_iff.mpr
  apply (ACResult.realize_ne_zero (ACResult.UnitCoeffs.pre (τ.cycle_multiplicity w).1 e)).mpr
  simpa only [ACResult.pre,ne_eq,List.map_eq_nil_iff] using (cycle_nonzero h ht).1

theorem disjoint_iff (h : OrbitInput dp γ)
    (ht : (τ,w) ∈ extended dp γ) (hu : (τ,v) ∈ extended dp γ)
    (he : Allowed dp γ e) (hf : Allowed dp γ f) :
    Disjoint (ACResult.realize ((τ.cycle w).pre e)).support
      (ACResult.realize ((τ.cycle v).pre f)).support ↔ (w,e) ≠ (v,f) := by
  rw [Finset.disjoint_left]
  constructor
  · intro hs heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨x,hx⟩ := support_nonempty h ht e
    exact hs hx hx
  · intro hn _ hx hy
    exact hn (recover h ht hu he hf hx hy)

theorem equal_iff (h : OrbitInput dp γ)
    (ht : (τ,w) ∈ extended dp γ) (hu : (τ,v) ∈ extended dp γ)
    (he : Allowed dp γ e) (hf : Allowed dp γ f) :
    ACResult.realize ((τ.cycle w).pre e) = ACResult.realize ((τ.cycle v).pre f) ↔
      (w,e) = (v,f) := by
  constructor
  · intro hh
    obtain ⟨x,hx⟩ := support_nonempty h ht e
    exact recover h ht hu he hf hx (hh ▸ hx)
  · rintro hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rfl

end DualPart.Choice
