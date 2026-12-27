import CombUnipotent.Analysis.SharpTests

/-! # Testing a putative bound on the first lift with a real exponent -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

variable {W η : ℝ} {f : S.G → ℂ}

theorem Upper.test {Y : Type*} [NormedAddCommGroup Y] {y : S.G → Y}
    (h : Upper S η f) (hw : S.sig.kind.nu S.sig.dim < η + W)
    (hy : AEStronglyMeasurable y S.dg)
    (hb : ∀ g, ‖y g‖ ≤ ‖f g‖ * damping S W g) : Integrable y S.dg := by
  obtain ⟨K,k,hk,hf⟩ := h
  let L := S.native.haar S.dg
  let J := S.sig.restrictedDensity L.subset L.pos
  have hd := mul_pos S.sig.kind.alpha_pos (sub_pos.mpr hw)
  apply L.cartan.decay J.nonneg y hy hd hk k
    (fun t ↦ growth S.sig.kind.alpha S.sig.kind.beta (S.sig.kind.nu S.sig.dim) η t -
      S.sig.kind.alpha * W * mass t)
    (by unfold growth rho mass moment; fun_prop) _ J.C
  · intro t
    refine (mul_le_mul_of_nonneg_left (J.upper t) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (second_exponent t S.sig.kind.beta_pos.le)) J.pos.le
  · intro g
    refine (hb g).trans ((mul_le_mul_of_nonneg_right (hf g) (exp_pos _).le).trans_eq ?_)
    change _ * damping S W g = K * poly k (S.native.coord g) *
      exp (growth S.sig.kind.alpha S.sig.kind.beta (S.sig.kind.nu S.sig.dim) η
        (S.native.coord g) - S.sig.kind.alpha * W * mass (S.native.coord g))
    rw [damping,reference,sub_eq_add_neg,exp_add,neg_mul,neg_mul,mul_assoc]

variable {φ : A.G → ℂ}

def slice (B : Oscillator (S.G × A.G) l) (φ : A.G → ℂ) (g : S.G) (x : A.G) :=
  B.vacuum (g,x) * φ x

def absolute (B : Oscillator (S.G × A.G) l) (φ : A.G → ℂ) (g : S.G) :=
  ∫ x, ‖slice B φ g x‖ ∂A.dg

def average (B : Oscillator (S.G × A.G) l) (φ : A.G → ℂ) (g : S.G) :=
  ∫ x, slice B φ g x ∂A.dg

private theorem by_slices {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh]
    (F : G → H → ℂ) (u : G → ℝ) (hu : ∀ g, 0 ≤ u g)
    (hm : StronglyMeasurable fun z : G × H ↦ F z.1 z.2 * (u z.1 : ℂ))
    (hi : ∀ g, Integrable (F g) dh)
    (hy : ∀ y : G → ℝ, AEStronglyMeasurable y dg →
      (∀ g, ‖y g‖ ≤ (∫ x, ‖F g x‖ ∂dh) * u g) → Integrable y dg) :
    Integrable (fun z : G × H ↦ F z.1 z.2 * (u z.1 : ℂ)) (dg.prod dh) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun g ↦ (hi g).mul_const (u g : ℂ),?_⟩
  apply hy _ hm.norm.integral_prod_right'.aestronglyMeasurable
  intro g
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hu g),integral_mul_const]
  exact le_rfl

theorem test_forward (hφ : Measurable φ) (hi : ∀ g, Integrable (slice B φ g) A.dg)
    (hf : ∀ g, absolute B φ g ≤ ‖f g‖) (hu : Upper S η f)
    (hw : S.sig.kind.nu S.sig.dim < η + W) :
    Integrable (integrand B φ (fun g ↦ (damping S W g : ℂ))) (S.dg.prod A.dg) := by
  have := A.σfinite
  have := S.σfinite
  have ht := (integrand_measurable B hφ (Last.real S W).meas).stronglyMeasurable
  refine by_slices (slice B φ) (damping S W) (fun _ ↦ (exp_pos _).le) ht hi ?_
  intro y hy he
  exact hu.test hw hy fun g ↦ (he g).trans (mul_le_mul_of_nonneg_right (hf g) (exp_pos _).le)

end BMSZ.Analysis.Sharp
