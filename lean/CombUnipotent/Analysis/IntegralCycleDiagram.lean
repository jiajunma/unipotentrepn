import CombUnipotent.Analysis.IntegralCycleNormalized

/-! # Turning a simultaneous sign into a marked row function -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
open BMSZ.Orbit.MYD _root_.ILS
variable {x : Module.End ℂ V} {η : G →* ℂ} {E F : ILS}
  (T : RowTests s x)

def flag (ε : T.rows → Bool) (n : ℕ) (a : ℂ) : Bool :=
  if h : (n,a) ∈ T.rows then ε ⟨(n,a),h⟩ else false

def entry (b : Bool) (z : ℤ) : ℤ := if b then -↑z.natAbs else ↑z.natAbs

def diagram (E : ILS) (ε : T.rows → Bool) : ILS :=
  E.mapIdx fun n z ↦ (entry (flag T ε n 1) z.1,entry (flag T ε n (-1)) z.2)

omit [FiniteDimensional ℂ V] in
theorem entry_abs (b : Bool) (z : ℤ) : (entry b z).natAbs = z.natAbs := by
  cases b <;> simp only [entry] <;> split_ifs <;> omega

omit [FiniteDimensional ℂ V] in
theorem diagram_row (E : ILS) (ε : T.rows → Bool) (n : ℕ) :
    (diagram T E ε).markedRows n = (entry (flag T ε n 1) (E.markedRows n).1,
      entry (flag T ε n (-1)) (E.markedRows n).2) := by
  simp only [diagram,markedRows,List.getD,List.getElem?_mapIdx]
  cases E[n]? <;> simp [entry]

omit [FiniteDimensional ℂ V] in
theorem diagram_cell (E : ILS) (ε : T.rows → Bool) (n : ℕ) {a : ℂ}
    (ha : a = 1 ∨ a = -1) :
    cell (diagram T E ε) n a = entry (flag T ε n a) (cell E n a) := by
  rcases ha with rfl|rfl <;> simp [cell,diagram_row,show (-1:ℂ) ≠ 1 by norm_num]

omit [FiniteDimensional ℂ V] in
theorem diagram_unmark (E : ILS) (ε : T.rows → Bool) :
    (diagram T E ε).unmark = E.unmark := by
  apply ILS.unmark_eq_of_signedRows (by simp [diagram])
  funext n
  rw [signedRows_eq,signedRows_eq,diagram_row]
  simp only [entry_abs]

omit [FiniteDimensional ℂ V] in
theorem diagram_fits (he : Fits C x E) (ε : T.rows → Bool) : Fits C x (diagram T E ε) := by
  intro n a ha
  rw [diagram_cell T E ε n ha,entry_abs,he n a ha]

omit [FiniteDimensional ℂ V] in
theorem diagram_bit (he : Fits C x E) (ε : T.rows → Bool) (i : T.rows) :
    signBit (cell (diagram T E ε) i.val.1 i.val.2) = bit (ε i) := by
  have hi := (T.active _).mp i.prop
  have hs := hi.2.2.1
  have hn := hi.2.2.2
  rw [← he _ _ hs] at hn
  rw [diagram_cell T E ε _ hs,flag,dite_eq_left i.prop]
  change signBit (entry (ε i) _) = _
  cases ε i <;> simp only [signBit,entry,bit] <;> split_ifs <;> first | rfl | omega

end BMSZ.Analysis.SectionTen.Moment.Cycle
