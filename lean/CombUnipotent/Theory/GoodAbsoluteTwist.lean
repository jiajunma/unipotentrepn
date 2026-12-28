import CombUnipotent.Theory.GoodAbsolutePass

/-! # Simultaneous absolute bounds for the character twists -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : ClassicalGroup} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} (χ : UnitaryCharacter A.G)

variable {p : Seminorm ℂ (CompletedTensor E (Model l))}
    {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
    (I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ Ω.coeff (1,g)) p q c)

omit [ContinuousSMul ℂ E] in
theorem twist_norm (g : A.G) (x y) :
    ‖χ.val g * I.integrand g x y‖ = ‖I.integrand g x y‖ := by
  rw [norm_mul,χ.unit,one_mul]

/-- At a fixed oscillator, the same two gauges and constant work for
all unitary twists of the input. The actual integral forms may differ. -/
def twist : MatrixIntegral A.dg (coefficients (χ.twist π) J)
    (fun g ↦ Ω.coeff (1,g)) p q c where
  integrand g := χ.val g • I.integrand g
  pure g x y u v := by
    change χ.val g * I.integrand g (pureTensor x y) (pureTensor u v) =
      J (χ.val g • π g x) u * _
    rw [I.pure,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
    rfl
  cont g := continuous_const.mul (I.cont g)
  absolute x y := by
    exact (I.absolute x y).norm.mono'
      (χ.cont.aestronglyMeasurable.mul (I.absolute x y).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g ↦ (twist_norm χ I g x y).le)
  bound x y := by
    change (∫ g, ‖χ.val g * I.integrand g x y‖ ∂A.dg) ≤ _
    simpa only [twist_norm] using I.bound x y
  left := I.left
  right := I.right

variable {p' : Seminorm ℂ (CompletedTensor E (Model l))}
    {q' : Seminorm ℂ (CompletedTensor V (Model l))} {c' : ℝ}
    (M : MatrixIntegral A.dg (coefficients (χ.twist π) J)
      (fun g ↦ Ω.coeff (1,g)) p' q' c')

theorem same_norm (g : A.G) (x y) :
    ‖M.integrand g x y‖ = ‖I.integrand g x y‖ := by
  have eq : M.integrand g = (twist χ I).integrand g := by
    apply tensor_ext _ _ (M.cont g) ((twist χ I).cont g)
    intro x y u v
    rw [M.pure,(twist χ I).pure]
  rw [eq]
  exact twist_norm χ I g x y

def twistEstimate {η : ℝ} (H : Estimate A.dg (radius A) η I.integrand) :
    Estimate A.dg (radius A) η M.integrand where
  p := H.p
  q := H.q
  c := H.c
  left := H.left
  right := H.right
  pos := H.pos
  integrable x y := by simpa only [same_norm χ I M] using H.integrable x y
  bound x y := by simpa only [same_norm χ I M] using H.bound x y

end BMSZ.Theory.GoodAbsolute
