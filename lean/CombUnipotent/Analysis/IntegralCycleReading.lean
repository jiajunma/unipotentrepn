import CombUnipotent.Analysis.IntegralCyclePattern

/-! # Recovering the printed marking on every determinant line -/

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
  {χ : G → ℂ} {u : T.rows → Y → Y}

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [bit] at h

omit [FiniteDimensional ℂ V] in
theorem scalar_signs {δ : T.rows → Bool}
    (h : ∀ i z, u i z = bit (δ i) • z) :
    signs T E u = finrank ℂ Y • generator (diagram T E δ) := by
  have ht : space u Finset.univ δ = ⊤ := eq_top_iff.mpr
    (fun y _ ↦ Submodule.subset_span (fun i _ ↦ h i y))
  rw [signs,Finset.sum_eq_single δ]
  · rw [ht,finrank_top]
  · intro ε _ he
    have hb : space u Finset.univ ε = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      intro y hy
      change y = 0
      by_contra hn
      apply he
      funext i
      apply bit_inj
      exact smul_left_injective ℂ hn
        ((hy i (Finset.mem_univ _)).symm.trans (h i y))
    rw [hb,finrank_bot,zero_smul]
  simp

omit [FiniteDimensional ℂ V] in
theorem weight_reading (hr : Realizes C k) (he : Fits C x E)
    (hf : Fits C x F) (ht : MYD.Typed k F) (r : Reading s x F η χ)
    (h : ∀ i z, u i z = χ (T.lift i) • z) :
    (weight T η E).value u = finrank ℂ Y • generator F := by
  have hs (i : T.rows) (z : Y) : scalar T η i • u i z = bit (pattern T F i) • z := by
    rw [h,r.probe (T.probe i) ((T.active _).mp i.prop).1,scalar,pattern_bit,
      mul_smul,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  have hp := scalar_signs T (E := E) hs
  rw [generator,diagram_pattern T hr he hf ht] at hp
  exact hp

omit [FiniteDimensional ℂ V] in
theorem line_reading (hr : Realizes C k) (he : Fits C x E)
    (hf : Fits C x F) (ht : MYD.Typed k F) (r : Reading s x F η χ)
    (h : ∀ i z, u i z = χ (T.lift i) • z) (h₁ : finrank ℂ Y = 1) :
    (weight T η E).value u = generator F := by
  rw [weight_reading T hr he hf ht r h,h₁,one_smul]

end BMSZ.Analysis.SectionTen.Moment.Cycle
