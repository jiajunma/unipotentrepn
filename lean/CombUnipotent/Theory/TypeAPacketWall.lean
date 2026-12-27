import CombUnipotent.Continuation.Survivors

/-! # Canonical comparison of wall evaluations on the same basal representation -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open Representation

open BMSZ.Counting.Continuation

namespace Wall
variable {H V B U T W Y : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ H V} (e : Evaluation ρ B U W) (f : Evaluation ρ B T Y)

theorem range_iff (b : B) :
    b ∈ Set.range e.lift ↔ e.basal b ∉ Coinvariants.ker ρ := by
  rw [← e.kernel,LinearMap.mem_ker]
  constructor
  · rintro ⟨u,rfl⟩
    rw [e.hit]
    exact e.irr.ne_zero u
  · exact e.survives b

theorem same_range (h : e.basal = f.basal) : Set.range e.lift = Set.range f.lift := by
  ext b
  rw [range_iff,range_iff,h]

def compare (h : e.basal = f.basal) : U ≃ T :=
  ((Equiv.ofInjective e.lift e.lift_injective).trans
    (Equiv.subtypeEquivRight (fun b ↦ Set.ext_iff.mp (same_range e f h) b))).trans (Equiv.ofInjective f.lift f.lift_injective).symm

theorem lifts (h : e.basal = f.basal) (u : U) :
    f.lift (compare e f h u) = e.lift u := by
  let y : Set.range f.lift := ⟨e.lift u,(same_range e f h) ▸ Set.mem_range_self u⟩
  exact congrArg Subtype.val ((Equiv.ofInjective f.lift f.lift_injective).apply_symm_apply y)

theorem unique (h : e.basal = f.basal) {a : U → T} (ha : ∀ u, f.lift (a u) = e.lift u) :
    a = compare e f h := by
  funext u
  exact f.lift_injective ((ha u).trans (lifts e f h u).symm)

theorem compare_coord (h : e.basal = f.basal) (u : U) (v : V) :
    f.irr.repr (f.ev v) (compare e f h u) = e.irr.repr (e.ev v) u := by
  rw [f.ev_coord,e.ev_coord,lifts,h]

end Wall

end BMSZ.Theory.TypeAPacket
