import CombUnipotent.Theory.SiegelJacobiCramer

/-!
# Products of minors parametrized by columns of a Young diagram

The labels of the variables are arbitrary. Evaluate all square
submatrices at the same identity block. Empty supports and the
empty diagram are included.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.SiegelJacobi
variable {ι : Type} {l : ℕ} (z : Fin l → Fin l → ι) (u : Fin l → ℕ)

def cut (k : ℕ) : Finset (Fin l) := univ.filter fun i ↦ k < u i

theorem mem_cut (i : Fin l) (k : ℕ) : i ∈ cut u k ↔ k < u i := by simp [cut]

def arrayOn (s : Finset (Fin l)) : Matrix s s (Poly ι) :=
  Matrix.of fun i j ↦ X (z i j)

def minor (s : Finset (Fin l)) : Poly ι := (arrayOn z s).det

def flag : Poly ι := ∏ k ∈ range (∑ i, u i), minor z (cut u k)

theorem minor_eval (v : ι → ℂ) (h : ∀ i j, v (z i j) = if i = j then 1 else 0)
    (s : Finset (Fin l)) : eval v (minor z s) = 1 := by
  rw [minor,RingHom.map_det]
  have he : (arrayOn z s).map (eval v) = 1 := by
    ext i j
    simp [arrayOn,h,Matrix.one_apply]
  change ((arrayOn z s).map (eval v)).det = _
  rw [he,Matrix.det_one]

theorem flag_ne (hz : Function.Injective (Function.uncurry z)) :
    flag z u ≠ 0 := by
  let v : ι → ℂ := Function.extend (Function.uncurry z)
    (fun p ↦ if p.1 = p.2 then 1 else 0) 0
  have he (i j) : v (z i j) = if i = j then 1 else 0 := hz.extend_apply _ _ (i,j)
  have hv : eval v (flag z u) = 1 := by simp [flag,minor_eval z v he]
  intro hc
  rw [hc,map_zero] at hv
  exact zero_ne_one hv

theorem outside_flag (a : ι) (h : ∀ i j, z i j ≠ a) :
    pderiv a (flag z u) = 0 := by
  have m (s : Finset (Fin l)) : pderiv a (minor z s) = 0 := by
    rw [minor,partial_det a _ 0]
    · simp
    intro i j
    exact pderiv_X_of_ne (h i j)
  rw [flag,Skew.Pf.product_rule (pderiv a) pderiv_one (fun _ _ ↦ pderiv_mul)]
  simp [m]

end BMSZ.Howe.JointTest
