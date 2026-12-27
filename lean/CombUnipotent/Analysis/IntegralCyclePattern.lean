import CombUnipotent.Analysis.IntegralCycleTyped

/-! # All and only the allowed markings, with no repetitions -/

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

open Graded
variable {k : Kind}

def pattern (F : ILS) (i : T.rows) : Bool := decide (cell F i.val.1 i.val.2 < 0)

omit [FiniteDimensional ℂ V] in
theorem pattern_bit (F : ILS) (i : T.rows) :
    bit (pattern T F i) = signBit (cell F i.val.1 i.val.2) := by
  simp [bit,pattern,signBit]

theorem diagram_typed (hr : Realizes C k) (hx : x ∈ C.p) (he : Fits C x E)
    (ε : T.rows → Bool) : MYD.Typed k (diagram T E ε) := by
  apply (typed_signs hr.row).mpr
  refine ⟨typed hr hx (diagram_fits T he ε),?_⟩
  intro i a ha hh
  rw [diagram_cell T E _ _ ha,flag] at hh
  rw [zero_add]
  split at hh
  next hi => exact ⟨((T.active _).mp hi).1,((T.active _).mp hi).2.1⟩
  simp [entry] at hh
  exact False.elim ((abs_nonneg _).not_gt hh)

omit [FiniteDimensional ℂ V] in
theorem diagram_injective (he : Fits C x E) :
    Function.Injective (fun ε ↦ (diagram T E ε).marked) := by
  intro ε δ h
  funext i
  have hi := (T.active _).mp i.prop
  have hv := (cell_eq _).mp (marked_eq.mp h i.val.1) i.val.2 hi.2.2.1
  have heq := congrArg signBit hv
  rw [diagram_bit T he,diagram_bit T he] at heq
  cases h₁ : ε i <;> cases h₂ : δ i <;> first | rfl | norm_num [h₁,h₂,bit] at heq

omit [FiniteDimensional ℂ V] in
theorem diagram_pattern (hr : Realizes C k) (he : Fits C x E)
    (hf : Fits C x F) (ht : MYD.Typed k F) :
    (diagram T E (pattern T F)).marked = F.marked := by
  apply marked_eq.mpr
  intro n
  apply (cell_eq n).mpr
  intro a ha
  have hw := (he n a ha).trans (hf n a ha).symm
  rw [diagram_cell T E _ _ ha,flag]
  split
  · simp only [entry,pattern,decide_eq_true_eq]
    split <;> omega
  next hi =>
    have hn : 0 ≤ cell F n a := by
      apply le_of_not_gt
      intro h
      have hu := ((typed_signs hr.row).mp ht).2 n a ha h
      rw [zero_add] at hu
      apply hi
      exact (T.active _).mpr ⟨hu.1,hu.2,ha,by rw [← hf n a ha]; omega⟩
    simp only [entry]
    split <;> first | contradiction | omega

theorem diagram_bijective (hr : Realizes C k) (hx : x ∈ C.p) (he : Fits C x E) :
    Set.BijOn (fun ε ↦ (diagram T E ε).marked) Set.univ
      {j | ∃ F : ILS, Fits C x F ∧ MYD.Typed k F ∧ F.marked = j} := by
  refine ⟨fun ε _ ↦ ⟨_,diagram_fits T he ε,diagram_typed T hr hx he ε,rfl⟩,
    (diagram_injective T he).injOn,?_⟩
  rintro _ ⟨F,hf,ht,rfl⟩
  exact ⟨_,Set.mem_univ _,diagram_pattern T hr he hf ht⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
