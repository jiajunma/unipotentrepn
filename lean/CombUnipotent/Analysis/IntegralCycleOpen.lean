import CombUnipotent.Analysis.IntegralCycleMinors

/-! # A principal open neighbourhood contained in one actual complex compact orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x y : Module.End ℂ V} {a : ℂ} {xs : DualPart}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

theorem rows_of_layers (hx : x ∈ C.p) (hy : y ∈ C.p)
    (he : ∀ n a, a = 1 ∨ a = -1 →
      finrank ℂ (layer C x n a) = finrank ℂ (layer C y n a)) :
    Graded.SameRows C C x y := by
  intro n a ha
  have ha' : a*a = 1 := by rcases ha with rfl|rfl <;> simp
  have hn : -a = 1 ∨ -a = -1 := by rcases ha with rfl|rfl <;> simp
  have he' (i : ℕ) : finrank ℂ (C.kernelEnd x i a) = finrank ℂ (C.kernelEnd y i a) := by
    have e := he i a ha
    rw [dim_layer hx i ha',dim_layer hy i ha',he (i+1) _ hn] at e
    exact Nat.add_right_cancel e
  have h := C.kernelEndPiece_add_finrank x n a
  rw [he',he'] at h
  have h' := C.kernelEndPiece_add_finrank y n a
  omega

theorem orbit_open (hx : x ∈ C.p) (hcol : HasColumns x xs) :
    ∃ f : Poly V, ev x f = 1 ∧ ∀ y ∈ C.p, Below y xs → ev y f ≠ 0 →
      ∃ i ∈ C.complexK, i.conj x = y := by
  choose p hp h using fun n ↦ layer_minor C x n (a := 1) (by simp)
  choose q hq k using fun n ↦ layer_minor C x n (a := -1) (by simp)
  refine ⟨∏ i ∈ Finset.range xs.length, p i * q i,by simp [hp,hq],?_⟩
  intro y hy hb hne
  rw [map_prod,Finset.prod_ne_zero_iff] at hne
  have hl (n : ℕ) : finrank ℂ (layer C x n 1) = finrank ℂ (layer C y n 1) ∧
      finrank ℂ (layer C x n (-1)) = finrank ℂ (layer C y n (-1)) := by
    have h₁ := hcol n
    have h₂ := hb n
    rw [range_layer hx] at h₁
    rw [range_layer hy] at h₂
    by_cases hi : n < xs.length
    · have hv := hne n (Finset.mem_range.mpr hi)
      rw [map_mul,mul_ne_zero_iff] at hv
      have := h n y hy hv.1
      have := k n y hy hv.2
      omega
    rw [List.drop_eq_nil_of_le (le_of_not_gt hi),List.sum_nil] at h₁ h₂
    omega
  have hc : HasColumns y xs := fun n ↦ by
    rw [← hcol n,range_layer hx,range_layer hy,(hl n).1,(hl n).2]
  apply (Graded.same_iff hx hy hcol.nilpotent hc.nilpotent).mp
  apply rows_of_layers hx hy
  rintro n a (rfl|rfl)
  · exact (hl n).1
  exact (hl n).2

end BMSZ.Analysis.SectionTen.Moment.Cycle
