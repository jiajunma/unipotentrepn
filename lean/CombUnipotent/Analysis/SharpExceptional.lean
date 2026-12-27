import CombUnipotent.Analysis.SharpTests

/-! # Classification of the failed absolute Fubini assertion on trivial input -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open ActualMargins
variable {S T U : Signature}

def unitOrder (T : Signature) := -(T.kind.nu T.dim)

theorem even_initial (h : S.kind = .Cstar ∨ S.kind = .Dstar)
    (hd : 0 < first S T (unitOrder T)) (hh : first S T (unitOrder T) ≤ 2) :
    first S T (unitOrder T) = 2 := by
  have he := dim_parity S
  have hs : S.dim % 2 = 0 := by rcases h with h|h <;> simpa [h] using he
  obtain ⟨k,hk⟩ : 2 ∣ S.dim := Nat.dvd_of_mod_eq_zero hs
  obtain ⟨z,hz⟩ := nu_integral T
  have eq : first S T (unitOrder T) = 2 * (((k : ℤ) - z : ℤ) : ℝ) := by
    rw [first,unitOrder,hz,hk]
    push_cast
    ring
  have h₁ : 0 < (k:ℤ)-z := by
    exact_mod_cast (show 0 < (((k:ℤ)-z : ℤ) : ℝ) by linarith)
  have h₂ : (k:ℤ)-z ≤ 1 := by
    exact_mod_cast (show (((k:ℤ)-z : ℤ) : ℝ) ≤ 1 by linarith)
  rw [eq,show (k:ℤ)-z = 1 by omega]
  norm_num

def Exceptional (S T U : Signature) : Prop :=
  (S.kind = .Cstar ∧ S.dim + 4 = 2*T.dim ∧ U.dim + 8 = 3*T.dim) ∨
  (S.kind = .Dstar ∧ S.dim = 2*T.dim ∧ U.dim + 4 = 3*T.dim)

theorem exceptional (h : T.kind = S.kind.dual) :
    Exceptional S T U ↔
    (S.kind = .Cstar ∨ S.kind = .Dstar) ∧ second S T U = 2 ∧ first S T (unitOrder T) = 2 := by
  constructor
  · rintro (⟨hs,h₁,h₂⟩|⟨hs,h₁,h₂⟩)
    · refine ⟨Or.inl hs,?_⟩
      have hx : (S.dim:ℝ)+4 = 2*T.dim := by exact_mod_cast h₁
      have hy : (U.dim:ℝ)+8 = 3*T.dim := by exact_mod_cast h₂
      simp only [second,first,unitOrder,h,hs,Kind.dual,Kind.nu]
      constructor <;> linarith
    · refine ⟨Or.inr hs,?_⟩
      have hx : (S.dim:ℝ) = 2*T.dim := by exact_mod_cast h₁
      have hy : (U.dim:ℝ)+4 = 3*T.dim := by exact_mod_cast h₂
      simp only [second,first,unitOrder,h,hs,Kind.dual,Kind.nu]
      constructor <;> linarith
  · rintro ⟨hs|hs,h₁,h₂⟩
    · refine Or.inl ⟨hs,?_,?_⟩ <;>
        simp only [second,first,unitOrder,h,hs,Kind.dual,Kind.nu] at h₁ h₂
      · exact_mod_cast (show (S.dim:ℝ)+4 = 2*T.dim by linarith)
      · exact_mod_cast (show (U.dim:ℝ)+8 = 3*T.dim by linarith)
    · refine Or.inr ⟨hs,?_,?_⟩ <;>
        simp only [second,first,unitOrder,h,hs,Kind.dual,Kind.nu] at h₁ h₂
      · exact_mod_cast (show (S.dim:ℝ) = 2*T.dim by linarith)
      · exact_mod_cast (show (U.dim:ℝ)+4 = 3*T.dim by linarith)

theorem exceptional_split {κ : ℕ} (e : Split S T U κ) :
    Exceptional S T U ↔ S.kind = .Cstar ∧ S.dim = 2*κ+4 := by
  have h₁ := e.ambient
  have h₂ := e.target
  constructor
  · rintro (⟨hs,h₃,_⟩|⟨hs,h₃,h₄⟩)
    · simp [ActualMargins.half,hs] at h₁
      exact ⟨hs,by omega⟩
    · simp [ActualMargins.half,hs] at h₁
      omega
  · rintro ⟨hs,h₃⟩
    simp [ActualMargins.half,hs] at h₁
    exact Or.inl ⟨hs,by omega,by omega⟩

end BMSZ.Analysis.Sharp
