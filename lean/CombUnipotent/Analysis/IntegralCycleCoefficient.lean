import CombUnipotent.Analysis.IntegralCycleTypedSpan

/-! # A single coefficient of the normalized quotient-line reading -/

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
variable {k : Kind} {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
  {χ : T.rows → ℂ} {u : T.rows → Y → Y}

omit [FiniteDimensional ℂ V] in
theorem unique_sign (hf : Fits C x E) {ε : T.rows → Bool}
    (h : (diagram T E ε).marked = F.marked) : ε = pattern T F := by
  funext i
  apply bit_inj
  have hv := (cell_eq _).mp (marked_eq.mp h i.val.1) i.val.2
    ((T.active _).mp i.prop).2.2.1
  exact (diagram_bit T hf ε i).symm.trans
    ((congrArg signBit hv).trans (pattern_bit T F i).symm)

omit [FiniteDimensional ℂ V] in
theorem coefficient (hr : Realizes C k) (he : Fits C x E)
    (hf : Fits C x F) (ht : MYD.Typed k F) (η : G →* ℂ) (w : T.rows → Y → Y) :
    (weight T η E).value w F.marked =
    (finrank ℂ (space (fun i y ↦ scalar T η i • w i y) Finset.univ (pattern T F)) : ℤ) := by
  change (signs T E (fun i y ↦ scalar T η i • w i y)) F.marked = _
  rw [signs,sum_apply,Finset.sum_eq_single (pattern T F)]
  · simp [generator,Finsupp.smul_single,diagram_pattern T hr he hf ht]
  · intro ε _ he'
    have hn : (diagram T E ε).marked ≠ F.marked := fun hh ↦ he' (unique_sign T he hh)
    simp [generator,Finsupp.smul_single,hn]
  simp

def testValues (η : G →* ℂ) (χ : T.rows → ℂ) (F : ILS) :=
  ∀ i, χ i = η (T.lift i) * signBit (cell F i.val.1 i.val.2)

omit [FiniteDimensional ℂ V] in
theorem line_coefficient (hr : Realizes C k) (he : Fits C x E)
    (hf : Fits C x F) (ht : MYD.Typed k F) (η : G →* ℂ)
    (h : ∀ i z, u i z = χ i • z) (h₁ : Nontrivial Y → finrank ℂ Y = 1) :
    (weight T η E).value u F.marked =
      if Nontrivial Y ∧ testValues T η χ F then 1 else 0 := by
  rw [coefficient T hr he hf ht]
  have hh (i : T.rows) {z : Y} (hz : z ≠ 0) :
      scalar T η i • u i z = bit (pattern T F i) • z ↔
      χ i = η (T.lift i) * signBit (cell F i.val.1 i.val.2) := by
    rw [scalar,h,← mul_smul,pattern_bit,(smul_left_injective ℂ hz).eq_iff]
    refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
    · rw [← h,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
    rw [h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  split
  next hs =>
    have hh' : space (fun i z ↦ scalar T η i • u i z) Finset.univ (pattern T F) = ⊤ := by
      apply eq_top_iff.mpr
      intro z _
      by_cases hz : z = 0
      · rw [hz]; exact Submodule.zero_mem _
      exact Submodule.subset_span fun i _ ↦ (hh i hz).mpr (hs.2 i)
    rw [hh',finrank_top,h₁ hs.1,Int.natCast_one]
  next hs =>
    have hh' : space (fun i z ↦ scalar T η i • u i z) Finset.univ (pattern T F) = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      intro z hz
      change z = 0
      by_contra hn
      exact hs ⟨⟨z,0,hn⟩,fun i ↦ (hh i hn).mp (hz i (Finset.mem_univ _))⟩
    rw [hh',finrank_bot,Int.natCast_zero]

end BMSZ.Analysis.SectionTen.Moment.Cycle
