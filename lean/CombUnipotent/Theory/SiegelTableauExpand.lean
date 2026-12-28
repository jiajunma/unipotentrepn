import CombUnipotent.Theory.SiegelTableauRows

/-! # Expansion under the left action -/

noncomputable section

namespace BMSZ.Theory.SiegelTableau
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder
open SiegelColumns SiegelMinor

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}
variable {x : Fin n → ℕ} {r N : ℕ}

theorem row_decomposition (L Y : H Q) (i : Fin m) (j : ℕ) :
    extend (L*Y) i j = ∑ k, L.val i k * extend Y k j := by
  by_cases h : j < m
  · simp only [SiegelColumns.extend,Matrix.of_apply,dite_eq_left h,mul_val,Matrix.mul_apply]
  simp [SiegelColumns.extend,h]

def coeff (L : H Q) (t u : Fin r → Fin m) : ℂ :=
  ∏ i, L.val (t i) (u i)

theorem minor_expansion (L Y : H Q) (t : Fin r → Fin m) :
    (sub (L*Y) t).det = ∑ u, coeff L t u * (sub Y u).det := by
  let d := (Matrix.detRowAlternating (n := Fin r) (R := ℂ)).toMultilinearMap
  let g : Fin r → Fin m → Fin r → ℂ := fun i k ↦
    L.val (t i) k • (fun j ↦ extend Y k j.val)
  have he : (sub (L*Y) t : Fin r → Fin r → ℂ) = fun i ↦ ∑ k, g i k := by
    ext i j
    change extend (L*Y) (t i) j.val = _
    rw [row_decomposition,Finset.sum_apply]
    rfl
  change d (sub (L*Y) t) = _
  rw [he,d.map_sum (α := fun _ ↦ Fin m) g]
  apply Finset.sum_congr rfl
  intro u _
  exact Matrix.detRowAlternating.map_smul_univ
    (fun i ↦ L.val (t i) (u i)) (sub Y u)

def weight (L : H Q) (T U : Pattern m N x) : ℂ :=
  ∏ j, coeff L (T j) (U j)

theorem expansion (L : H Q) (T : Pattern m N x) :
    SiegelRegular.left L (tableau Q T) = ∑ U, weight L T U • tableau Q U := by
  ext Y
  rw [SiegelRegular.left_apply,Finset.sum_apply]
  simp only [tableau,minor_expansion]
  rw [Fintype.prod_sum (κ := fun j : Fin N ↦ Fin (height x j.val) → Fin m)]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_mul_distrib]
  rfl

theorem stable (hm : 0 < m) (Q : Form (Fin m) b) (x : Dominant n) :
    SiegelRegular.Stable (space Q x) := by
  rw [span hm]
  intro L
  let W := Submodule.span ℂ (Set.range (tableau (N := ∑ i, x.val i) (x := x.val) Q))
  suffices W ≤ W.comap (SiegelRegular.left L) from fun _ hv ↦ this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨T,rfl⟩
  change SiegelRegular.left L (tableau Q T) ∈ W
  rw [expansion]
  exact W.sum_mem fun U _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self U))

end BMSZ.Theory.SiegelTableau
