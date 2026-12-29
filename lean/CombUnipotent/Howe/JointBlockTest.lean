import CombUnipotent.Howe.JointCoefficient

/-!
# A simultaneous highest coefficient from the two matrix triangles

The hypotheses only concern the entries of infinitesimal matrices
and the Cartan normalization. The same minor polynomial and the
same coefficient apply to each factor.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)
variable {l : ℕ} (z : Fin l → Fin l → ι)
open BMSZ.Theory.GoodOscillator BMSZ.Howe.CenterTransfer

variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B} {n : ℕ}
  (T : Triangle g n) (μ : List ℂ) (w : B →ₐ[ℂ] Module.End ℂ (Poly ι))
  [FiniteDimensional ℂ E]

theorem block_highest (u : Fin l → ℕ) (hu : Antitone u) (hz : Function.Injective (Function.uncurry z))
    (ha : ∀ x : T.upper, ∃ Y ∈ H.g, w x.val = Quantization.quantize H (letters b) Y ∧
      PositiveBlock b z Y)
    (hb : ∀ x : T.lower, ∃ Y ∈ H.g, w x.val = Quantization.quantize H (letters b) Y ∧
      NegativeBlock b z Y)
    (ht : ∀ x : T.torus, ∃ Y ∈ H.g, w x.val = Quantization.quantize H (letters b) Y ∧
      ∃ a c, DiagonalBlock b z Y a c ∧
        (∑ i, (u i : ℂ) * (a i + c i)) + diagonalSum (linearPart b Y) / 2 =
          T.weight μ x - T.rho x) :
    Highest T μ ((coefficient (flag z u)).comp w.toLinearMap) := by
  apply highest_of_vector T μ w _ (flag_ne z u hz)
  · intro x
    obtain ⟨Y,hy,e,h⟩ := ha x
    rw [e]
    exact positive_flag b z hy hu h
  · intro x p
    obtain ⟨Y,hy,e,h⟩ := hb x
    rw [e]
    exact negative_flag b z hy hu h p
  intro x
  obtain ⟨Y,hy,e,_,_,h,he⟩ := ht x
  rw [e,diagonal_flag b z hy hu h,he]

end BMSZ.Howe.JointTest
