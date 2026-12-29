import CombUnipotent.Annihilator.HighestCoefficient
import CombUnipotent.Annihilator.CartanProjection

/-! # Discarding the lower terms from the shift by ρ -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}



namespace Flag

/-- Linear functions on the space of parameters. -/
def weightEval (B : Flag D) : B.h →ₗ[ℂ] (B.Weight → ℂ) where
  toFun H μ := μ H
  map_add' x y := funext fun μ ↦ μ.map_add x y
  map_smul' a x := funext fun μ ↦ μ.map_smul a x

/-- A linear functional annihilating all products of fewer than d linear functions. -/
def Short (t : Dual ℂ (B.Weight → ℂ)) (d : ℕ) : Prop :=
  ∀ l : List B.h, l.length < d → t (word B.weightEval l) = 0

theorem Short.pullback {t : Dual ℂ (B.Weight → ℂ)} {d : ℕ} (h : Short t d)
    {I : Type} (g : I → B.h) (l : List I) (hl : l.length < d) :
    t (word (B.weightEval ∘ g) l) = 0 := by
  simpa only [word,List.map_map] using h (l.map g) (by simpa using hl)

theorem Short.discard_shift {t : Dual ℂ (B.Weight → ℂ)} {d : ℕ}
    (h : Short t d) (ρ : B.Weight) (l s : List B.h) (hl : s.length + l.length ≤ d) :
    t (word B.weightEval s * word (fun H μ ↦ (μ-ρ) H) l) =
      t (word B.weightEval (s++l)) := by
  induction l generalizing s with
  | nil => simp [word]
  | cons H l ih =>
    rw [List.length_cons] at hl
    have hs := ih (s++[H]) (by rw [List.length_append,List.length_singleton]; omega)
    have hu := ih s (by omega)
    rw [h _ (by rw [List.length_append]; omega)] at hu
    have e : (fun μ : B.Weight ↦ (μ-ρ) H) = B.weightEval H - (ρ H) • 1 := by
      ext μ
      simp [weightEval]
    rw [word_cons,e,sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,
      map_sub,map_smul,hu,smul_zero,sub_zero,← mul_assoc]
    simpa [word,mul_assoc] using hs

namespace Roots
variable (R : B.Roots) {ι : Type} (b : Basis ι ℂ B.b)

/-- The full family of highest coefficients. -/
def topMap : D.U →ₗ[ℂ] (B.Weight → ℂ) where
  toFun u μ := R.highestCoefficient b μ u
  map_add' x y := funext fun μ ↦ map_add (R.highestCoefficient b μ) x y
  map_smul' a x := funext fun μ ↦ map_smul (R.highestCoefficient b μ) a x

def generatorSymbol : D.L →ₗ[ℂ] (B.Weight → ℂ) :=
  B.weightEval.comp R.cartanProjection

theorem weight_word_apply (l : List B.h) (μ : B.Weight) :
    word (fun H ν ↦ (ν-R.rho) H) l μ = word (μ-R.rho) l := by
  induction l with
  | nil => simp [word]
  | cons H l ih => rw [word_cons,word_cons,Pi.mul_apply,ih]

theorem topMap_ordered (s : Multiset R.positive) (m : Multiset ι) :
    R.topMap b (R.splitBasis b R.rho (s,m)) =
      (if s = 0 then (1 : B.Weight → ℂ) else 0) *
        word (fun H μ ↦ (μ-R.rho) H) (m.toList.map (B.pr ∘ b)) := by
  ext μ
  change R.highestCoefficient b μ _ = _
  rw [R.top_word,Pi.mul_apply,R.weight_word_apply]
  split <;> simp [word,Function.comp_def]

end Roots
end Flag
end BMSZ.Counting.Continuation.AV
