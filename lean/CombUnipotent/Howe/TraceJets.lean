import CombUnipotent.Howe.TracePatching
import CombUnipotent.Howe.ScaledWord

/-! # Contracting rescaled words against a continuous functional -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}

def signedJets (w : List (Fin n)) (φ : 𝓢(Box n, ℂ)) : 𝓢(Box n, ℂ) :=
  (-1 : ℂ)^w.length • jets w φ

theorem raw_jets (w : List (Fin n)) (φ : 𝓢(Box n, ℂ)) (ξ : Box n) :
    raw n (signedJets w φ) ξ = evalList (frequencies ξ) w * raw n φ ξ := by
  induction w generalizing φ with
  | nil => simp [signedJets,jets,evalList]
  | cons j w ih =>
    have he : signedJets (j :: w) φ = -(signedJets w (∂_{axis j} φ)) := by
      simp [signedJets,jets,pow_succ]
    rw [he,map_neg,neg_apply,ih,raw_derivative,evalList,frequencies,phase]
    ring

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E]

theorem eval_product (D : Fin n → E →L[ℂ] E) (w : List (Fin n)) :
    evalList (fun i ↦ (D i).toLinearMap) w = (product D w).toLinearMap := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [evalList,ih]
    rfl

def testOperator (L : E →L[ℂ] ℂ) (x : E) : Module.End ℂ E →ₗ[ℂ] ℂ where
  toFun T := L (T x)
  map_add' T U := by simp
  map_smul' c T := by simp

theorem test_product (D : Fin n → E →L[ℂ] E) (w : List (Fin n))
    (L : E →L[ℂ] ℂ) (x : E) :
    testOperator L x (evalList (fun i ↦ (D i).toLinearMap) w) = L (product D w x) := by
  rw [eval_product]
  rfl

end BMSZ.Howe.Scale
