import CombUnipotent.Howe.JointLetters

/-!
# The canonical commutation relation with the Schwartz constant

Check both halves of the symplectic basis against an arbitrary
letter and extend in the first argument.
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

variable [FiniteDimensional ℂ E]
include b in
theorem darboux_ext {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (L M : E →ₗ[ℂ] Z) (he : ∀ i, L (b.e i) = M (b.e i))
    (hf : ∀ i, L (b.f i) = M (b.f i)) : L = M := by
  ext x
  rw [← expand_skew b x]
  simp only [map_add,map_sum,map_smul,he,hf]

theorem letters_ccr : Quantization.CCR H (letters b) := by
  intro x y
  let N := Module.End ℂ (Poly ι)
  let L := (LinearMap.mul ℂ N).flip (letters b y) - LinearMap.mul ℂ N (letters b y)
  let F := L.comp (letters b)
  let G := ((2*I) • H.B.flip y).smulRight (1 : Module.End ℂ (Poly ι))
  suffices h : F = G from DFunLike.congr_fun h x
  apply darboux_ext b
  · intro i
    apply LinearMap.ext
    intro p
    change letters b (b.e i) (letters b y p) - letters b y (letters b (b.e i) p) =
      (2*I*H.B (b.e i) y) • p
    rw [letters_e,letters_e,letter_e_comm,sub_add_cancel_left]
    change -((-2*I*H.B (b.e i) y) • p) = _
    rw [neg_mul,neg_mul,neg_smul,neg_neg]
  · intro i
    apply LinearMap.ext
    intro p
    change letters b (b.f i) (letters b y p) - letters b y (letters b (b.f i) p) =
      (2*I*H.B (b.f i) y) • p
    rw [letters_f,letters_f,letter_f_comm,add_sub_cancel_left]
    rfl

end BMSZ.Howe.JointTest
