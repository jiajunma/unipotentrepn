import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Analysis.IntegralCycleGradedLaw

/-! # Free signs in the six types are exactly the tested primitive factors -/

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
variable {k : Kind} {n : ℕ}

omit [FiniteDimensional ℂ V] in
theorem free_at (h : RowType C k n) :
    free k ↔ C.d = (-1:ℂ)^n ∧ C.ε = (-1:ℂ)^n := by
  have hz (a : ℂ) : a * (-1)^n = 1 ↔ a = (-1)^n := by
    constructor
    · intro ha
      have hu := congrArg (· * (-1)^n) ha
      rwa [mul_assoc,neg_one_square,mul_one,one_mul] at hu
    intro ha; rw [ha,neg_one_square]
  constructor
  · intro hf
    have hd := h.dot
    have he := h.square
    rw [ite_eq_left hf.1,hz] at hd
    rw [hd,ite_eq_right (by simp [hf.2]),hz] at he
    exact ⟨hd,he⟩
  rintro ⟨hd,he⟩
  have hh := h.dot
  have hs := h.square
  rw [hd,neg_one_square] at hh
  rw [he,hd,neg_one_square] at hs
  constructor
  · cases ha : oddFree k <;> first | rfl | norm_num [ha] at hh
  cases ha : quaternionic k <;> first | rfl | norm_num [ha] at hs

omit [FiniteDimensional ℂ V] in
theorem typed_signs (h : RowType C k n) :
    MYD.Typed k E ↔ SYD.Typed k E.unmark ∧
      ∀ i a, a = 1 ∨ a = -1 → cell E i a < 0 →
        C.d = (-1:ℂ)^(n+i) ∧ C.ε = (-1:ℂ)^(n+i) := by
  induction E generalizing k n with
  | nil =>
    refine ⟨fun _ ↦ ⟨trivial,?_⟩,fun _ ↦ trivial⟩
    intro i a _ hc
    simp [cell,markedRows] at hc
  | cons z E ih =>
    rw [MYD.Typed]
    change Allowed k z ∧ MYD.Typed k.dual E ↔
      (RowOK k (SYD.absPair z) ∧ SYD.Typed k.dual (ILS.unmark E)) ∧ _
    rw [ih h.next]
    constructor
    · rintro ⟨⟨hr,hz⟩,he,ht⟩
      refine ⟨⟨hr,he⟩,?_⟩
      rintro (_|i) a ha hc
      · rw [add_zero]
        apply (free_at h).mp
        refine hz.resolve_right fun hp ↦ ?_
        change (if a = 1 then z.1 else z.2) < 0 at hc
        split at hc <;> omega
      rw [show n+i.succ = n+1+i by omega]
      exact ht i a ha hc
    rintro ⟨⟨hr,he⟩,ht⟩
    refine ⟨⟨hr,or_iff_not_imp_left.mpr (fun hh ↦ ?_)⟩,he,?_⟩
    · have hz (a : ℂ) (ha : a = 1 ∨ a = -1) : 0 ≤ cell (z::E) 0 a := by
        apply le_of_not_gt
        exact fun hc ↦ hh ((free_at h).mpr (by simpa using ht 0 a ha hc))
      exact ⟨by simpa [cell,markedRows] using hz 1 (.inl rfl),
        by simpa [cell,markedRows,show (-1:ℂ) ≠ 1 by norm_num] using hz (-1) (.inr rfl)⟩
    intro i a ha hc
    rw [show n+1+i = n+i.succ by omega]
    exact ht i.succ a ha hc

end BMSZ.Analysis.SectionTen.Moment.Cycle
