import CombUnipotent.MYD.QuasiCriterion
import CombUnipotent.Construction.Quasi

/-! # Sharp support size and the converse to the fixed-form assertion -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting
open scoped Classical
variable {xs : DualPart} {s : Kind} {z : Signs}

/-- The determinant twist changes neither the number of marked points
nor the number of underlying signed orbits. -/
theorem Node.cycle_size (p : Node xs) (e : Fin 2) :
    (p.cycle e).support.card = (p.t.cycle p.w).length ∧
    ((p.cycle e).support.image ILS.MarkedPoint.forget).card = (p.t.cycle p.w).length := by
  have hm := (p.t.cycle_multiplicity p.w).pre e
  rw [cycle,ACResult.support_card_eq_length hm,ACResult.signed_card_eq_length hm]
  simp [ACResult.pre]

theorem ordinaryCycle_signed_card (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (t : Labels xs s z) :
    ((ordinaryCycle h hr z t).support.image ILS.MarkedPoint.forget).card =
      (ordinaryCycle h hr z t).support.card :=
  Finset.card_image_iff.mpr (simple h hr t).2.1

/-- The bound holds separately for each signature and each determinant. -/
theorem ordinaryCycle_size_le (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (t : Labels xs s z) :
    (ordinaryCycle h hr z t).support.card ≤ maxCycleSize xs (root s) := by
  let p := nodeEquiv h hr z t.1
  have ho : ordinary p.val.t.γ = ordinary (root s) := p.prop.1.trans (root_ordinary hr).symm
  rw [ordinaryCycle,(Node.cycle_size _ _).1,← maxCycleSize_of_ordinary ho]
  exact cycle_size_le p.val.valid p.val.mem

/-- The maximum ranges over all signatures. One extended parameter
attains it for all its permitted determinant translates. -/
theorem ordinaryCycle_size_attained (h : OrbitInput xs (root s)) (hr : quaternionic s = false) :
    ∃ (z : Signs) (a : ExtendedAt xs s z), ∀ e : Fin (twists xs s),
      (ordinaryCycle h hr z (a,e)).support.card = maxCycleSize xs (root s) := by
  obtain ⟨τ,ho,ht,hp⟩ := cycle_size_attained h
  let p : AtKind xs s τ.signature :=
    ⟨⟨τ,∅,h.of_ordinary ho.symm,ht.extended_empty⟩,ho.trans (root_ordinary hr),rfl⟩
  refine ⟨τ.signature,(nodeEquiv h hr τ.signature).symm p,fun e ↦ ?_⟩
  simp only [ordinaryCycle,Equiv.apply_symm_apply,(Node.cycle_size _ _).1]
  exact hp ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))

theorem quasi_iff_ordinary_singleton (h : OrbitInput xs (root s)) (hr : quaternionic s = false) :
    Quasi xs (root s) ↔
      ∀ z (t : Labels xs s z), (ordinaryCycle h hr z t).support.card = 1 := by
  constructor
  · intro hq z t
    have hu := ordinaryCycle_size_le h hr t
    rw [(maxCycleSize_eq_one h).mpr hq] at hu
    have hl := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr (simple h hr t).1)
    omega
  · intro hs
    obtain ⟨z,a,ha⟩ := ordinaryCycle_size_attained h hr
    let e : Fin (twists xs s) := ⟨0,by unfold twists; split <;> decide⟩
    exact (maxCycleSize_eq_one h).mp ((ha e).symm.trans (hs z (a,e)))

/-- Across all real forms even containment in the single-diagram fibre
forces the quasi-distinguished hypothesis of the bijection. -/
theorem quasi_iff_ordinary_fibres (h : OrbitInput xs (root s)) (hr : quaternionic s = false) :
    Quasi xs (root s) ↔
      ∀ z, Set.range (ordinaryCycle h hr z) ⊆ DiagramFibre xs (root s) z := by
  constructor
  · exact fun hq z ↦ (quasi_labels h hr hq z).2.subset
  · intro hs
    refine (quasi_iff_ordinary_singleton h hr).mpr (fun z t ↦ ?_)
    obtain ⟨E,_,_,he⟩ := hs z ⟨t,rfl⟩
    rw [← he]
    simp [ACResult.realize]

end BMSZ.Construction
