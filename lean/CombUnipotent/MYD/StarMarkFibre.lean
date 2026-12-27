import CombUnipotent.MYD.StarMarkEquiv
import CombUnipotent.CountingProof.QuaternionicFixed

/-! # Fixed shape and real form in Construction (9.30) -/

namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {xs : DualPart} {z : Signs} {u v : SYD.Cycle}

/-- Marks on a single signed diagram, using its integral basis element. -/
def overSigned (s : Kind) (u : SYD.Cycle) : Set MarkedCycle :=
  {c | ∃ E, Typed s E ∧ generator E = c ∧ basis E.unmark = u}

/-- One marked diagram with the specified complex shape and ordered
signature. Shape is equality of column functions, even at zero rank. -/
def markedFibre (s : Kind) (xs : DualPart) (z : Signs) : Set MarkedCycle :=
  {c | ∃ E, Typed s E ∧ HasShape E.unmark xs ∧ sig E.unmark = z ∧ generator E = c}

theorem overSigned_forget {c : MarkedCycle} (hc : c ∈ overSigned s u) : forget c = u := by
  obtain ⟨E,_,rfl,rfl⟩ := hc
  exact forget_generator E

theorem overSigned_disjoint (hne : u ≠ v) (s : Kind) :
    Disjoint (overSigned s u) (overSigned s v) :=
  Set.disjoint_left.mpr fun _ hc hd ↦ hne ((overSigned_forget hc).symm.trans (overSigned_forget hd))

private theorem point_shape {F G : SYD} (hp : point F = point G) (h : HasShape G xs) :
    HasShape F xs := by
  suffices ∀ i, (cols F).getD i 0 = (cols G).getD i 0 from fun i ↦ (this i).trans (h i)
  clear h
  intro i
  induction i generalizing F G with
  | zero =>
    change first (cols F) = first (cols G)
    rw [first_cols,first_cols,rows_congr hp]
  | succ i ih =>
    rw [get_tail,get_tail,tail_cols,tail_cols]
    exact ih (point_tail hp)

/-- Equation (9.30) as a disjoint union on row functions for all six types. -/
theorem markedFibre_union (s : Kind) (xs : DualPart) (z : Signs) :
    markedFibre s xs z = ⋃ u ∈ Quaternionic.Fibre s xs z, overSigned s u := by
  ext c
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨E,ht,hh,hz,rfl⟩
    exact ⟨_,⟨E.unmark,Typed.signed ht,hh,hz,rfl⟩,E,ht,rfl,rfl⟩
  · rintro ⟨u,⟨F,_,hf,hz,he⟩,E,ht,rfl,he'⟩
    have hp := Quaternionic.basis_iff.mp (he'.trans he.symm)
    exact ⟨E,ht,point_shape hp hf,(fc_sig_congr hp).2.trans hz,rfl⟩

theorem forget_mem {c : MarkedCycle} (hc : c ∈ markedFibre s xs z) :
    forget c ∈ Quaternionic.Fibre s xs z := by
  obtain ⟨E,ht,hh,hz,rfl⟩ := hc
  exact ⟨E.unmark,Typed.signed ht,hh,hz,(forget_generator E).symm⟩

theorem putMarks_mem (hu : u ∈ Quaternionic.Fibre s xs z) :
    putMarks u ∈ markedFibre s xs z := by
  obtain ⟨F,ht,hh,hz,rfl⟩ := hu
  refine ⟨positive F,positive_typed ht,?_,?_,(putMarks_basis F).symm⟩
  · rwa [positive_unmark]
  · rwa [positive_unmark]

theorem markedFibre_span {c : MarkedCycle} (hc : c ∈ markedFibre s xs z) :
    c ∈ markedSpan s := by
  obtain ⟨E,ht,_,_,rfl⟩ := hc
  exact generator_mem ht

/-- The fibre over each individual signed orbit in a quaternionic type. -/
theorem overSigned_star (hq : quaternionic s) (hu : u ∈ Quaternionic.Fibre s xs z) :
    overSigned s u = {putMarks u} := by
  ext c
  constructor
  · intro hc
    rw [Set.mem_singleton_iff,← overSigned_forget hc]
    obtain ⟨E,ht,rfl,_⟩ := hc
    exact (putMarks_forget hq (generator_mem ht)).symm
  · rintro rfl
    obtain ⟨F,ht,_,_,rfl⟩ := hu
    exact ⟨positive F,positive_typed ht,(putMarks_basis F).symm,by rw [positive_unmark]⟩

/-- The pointwise inverse preserves both the prescribed shape and real form. -/
noncomputable def starFibre (hq : quaternionic s) (xs : DualPart) (z : Signs) :
    markedFibre s xs z ≃ Quaternionic.Fibre s xs z where
  toFun c := ⟨forget c.val,forget_mem c.prop⟩
  invFun u := ⟨putMarks u.val,putMarks_mem u.prop⟩
  left_inv c := Subtype.ext (putMarks_forget hq (markedFibre_span c.prop))
  right_inv u := Subtype.ext (forget_putMarks u.val)

end BMSZ.Orbit.MYD
