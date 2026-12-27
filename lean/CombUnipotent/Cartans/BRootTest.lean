import CombUnipotent.Cartans.BEmbedding

/-! # Root tests for the signed real involution in type B -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Roots Sum

namespace RootTest
variable {K : Type} (σ : SignedPerm K) (h : ℂ)

/-- The signs h = 1 and h = -1 test real and imaginary roots respectively.
Only one of each opposite pair needs testing. -/
def Short (i : K) : Prop := ∀ a : K → ℂ, σ.ε i * a (σ.π i) = h * a i

def Long (i j : K) (z : ℂ) : Prop :=
  ∀ a : K → ℂ, σ.ε i * a (σ.π i) + z * (σ.ε j * a (σ.π j)) = h * (a i + z * a j)

private theorem nz (i : K) : σ.ε i ≠ 0 := by
  rcases σ.signs i with he|he <;> simp [he]

theorem short_iff (i : K) : Short σ h i ↔ σ.π i = i ∧ σ.ε i = h := by
  constructor
  · intro H
    have he := H (fun _ ↦ 1)
    simp at he
    refine ⟨?_,he⟩
    by_contra hn
    have hb := H (fun k ↦ if k = σ.π i then 1 else 0)
    simp [Ne.symm hn,nz σ i] at hb
  · rintro ⟨hp,hs⟩ a
    rw [hp,hs]

theorem long_iff {i j : K} (hne : i ≠ j) {z : ℂ} (hz : z*z = 1) :
    Long σ h i j z ↔
      (Short σ h i ∧ Short σ h j) ∨
      (σ.π i = j ∧ σ.π j = i ∧ σ.ε i = h*z ∧ σ.ε j = h*z) := by
  have zn : z ≠ 0 := by intro he; simp [he] at hz
  have np : σ.π i ≠ σ.π j := σ.π.injective.ne hne
  constructor
  · intro H
    have hi := H (fun k ↦ if k = σ.π i then 1 else 0)
    have hj := H (fun k ↦ if k = σ.π j then 1 else 0)
    simp only [np,np.symm,↓reduceIte,mul_zero,zero_add,add_zero,mul_one] at hi hj
    have hx : σ.π i = i ∨ σ.π i = j := by
      by_contra! hh
      simp [hh.1.symm,hh.2.symm,nz] at hi
    have hy : σ.π j = i ∨ σ.π j = j := by
      by_contra! hh
      simp [hh.1.symm,hh.2.symm,nz,zn] at hj
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact (np (hx.trans hy.symm)).elim
    · simp [hx,hne.symm] at hi
      simp [hy,hne] at hj
      exact Or.inl ⟨(short_iff ..).mpr ⟨hx,hi⟩,(short_iff ..).mpr
        ⟨hy,mul_left_cancel₀ zn (hj.trans (mul_comm h z))⟩⟩
    · simp [hx,hne] at hi
      simp [hy,hne.symm] at hj
      exact Or.inr ⟨hx,hy,hi,mul_left_cancel₀ zn (by rw [hj,mul_left_comm,hz,mul_one])⟩
    · exact (np (hx.trans hy.symm)).elim
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂,h₃,h₄⟩) a
    · rw [h₁ a,h₂ a]
      ring
    · rw [h₁,h₂,h₃,h₄]
      calc
        _ = h * ((z*z) * a i + z * a j) := by ring
        _ = _ := by rw [hz,one_mul]

end RootTest

end BMSZ.Counting.CartanB
