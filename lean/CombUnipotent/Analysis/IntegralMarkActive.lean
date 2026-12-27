import CombUnipotent.Analysis.IntegralMarkCut

/-! # Only the ordinary orthogonal rows require comparison -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}

def ordinaryGrade (s : BMSZ.Analysis.Kind) : ℂ := if oddFree s then 1 else -1

theorem ordinaryGrade_dual (s : BMSZ.Analysis.Kind) :
    ordinaryGrade s.dual = -ordinaryGrade s := by
  cases s <;> simp [ordinaryGrade,BMSZ.Analysis.Kind.dual,oddFree]

theorem ordinaryGrade_root (γ : RootType) :
    ordinaryGrade (ordinary γ) = if γ = .C ∨ γ = .M then -1 else 1 := by
  cases γ <;> rfl

theorem typed_inactive {s : BMSZ.Analysis.Kind} (h : MYD.Typed s E)
    (n : ℕ) (hn : ordinaryGrade s ≠ (-1:ℂ)^n) (a : ℂ) :
    signBit (cell E n a) = 1 := by
  induction n generalizing E s with
  | zero =>
    have hh : ¬ free s := fun hv ↦ hn (by simp [ordinaryGrade,hv.1])
    obtain ⟨h₁,h₂⟩ := h.head.2.resolve_left hh
    rw [signBit_survive,cell_zero]
    split <;> assumption
  | succ n ih =>
    have ht : MYD.Typed s.dual E.tail := by cases E with
      | nil => trivial
      | cons z E => exact h.2
    rw [← cell_tail]
    apply ih ht
    rw [ordinaryGrade_dual]
    intro hx
    apply hn
    rw [pow_succ',← hx,neg_one_mul,neg_neg]

theorem head_active (γ : RootType) (F : ILS) :
    HeadOK γ F ↔ (ordinaryGrade (ordinary γ) = 1 →
      ∀ a : ℂ, a = 1 ∨ a = -1 → cell F 0 a ≠ 0 → signBit (cell F 0 a) = 1) := by
  rw [ordinaryGrade_root]
  by_cases h : γ = .C ∨ γ = .M
  · have hh : HeadOK γ F := h.elim (fun hb ↦ .inl hb) (fun hm ↦ .inr (.inl hm))
    simp [hh,h,show (-1:ℂ) ≠ 1 by norm_num]
  rw [ite_eq_right h]
  have hh : HeadOK γ F ↔ mark F = intPair (hd F.unmark) := by
    unfold HeadOK
    tauto
  rw [hh,← abs_mark]
  simp only [intPair,absPair,Prod.ext_iff,cell_zero,signBit_survive]
  constructor
  · rintro ⟨h₁,h₂⟩ _ b _ _
    split <;> omega
  · intro H
    have h₁ := H trivial 1 (.inl rfl)
    have h₂ := H trivial (-1) (.inr rfl)
    simp at h₁
    simp only [ite_eq_right (show (-1:ℂ) ≠ 1 by norm_num)] at h₂
    omega

def ActiveSigns (C : ClassicalSpace V) (E R : ILS) :=
  ∀ n b, b = 1 ∨ b = -1 → C.d = (-1:ℂ)^(n+1) → cell R n b ≠ 0 →
    signBit (cell E n b) = signBit (cell R n b)

omit [FiniteDimensional ℂ V] in
theorem active_iff {s : BMSZ.Analysis.Kind} (hd : C.d = ordinaryGrade s)
    (hE : MYD.Typed s.dual E) (hR : MYD.Typed s.dual R) :
    ActiveSigns C E R ↔ EqualSigns E R := by
  constructor
  · intro h n b hb hn
    by_cases ht : C.d = (-1:ℂ)^(n+1)
    · exact h n b hb ht hn
    have hh : ordinaryGrade s.dual ≠ (-1:ℂ)^n := by
      rw [ordinaryGrade_dual,← hd]
      intro hx
      apply ht
      rw [pow_succ',← hx,neg_one_mul,neg_neg]
    rw [typed_inactive hE n hh,typed_inactive hR n hh]
  exact fun h n b hb _ hn ↦ h n b hb hn

end BMSZ.ClassicalSpace.PolarOrbit
