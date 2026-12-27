import CombUnipotent.Analysis.DoubleData

/-! # The product pairing (7.8) on the complete threefold tensor -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}

/-- Parenthesization with the two original factors first. -/
abbrev Triple (E F J : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup J] [Module ℂ J] [TopologicalSpace J] :=
  CompletedTensor (CompletedTensor E F) J

def triple (x : E) (y : F) (j : J) : Triple E F J := pureTensor (pureTensor x y) j

/-- Simultaneous extension of the three coefficients and integration. -/
structure DoubleIntegral (dh : Measure H) (dg : Measure G) (A : G → Pairing E U)
    (B : H × G → Pairing F V) (C : H → Pairing J Z) where
  integrand : H × G → Pairing (Triple E F J) (Triple U V Z)
  pure : ∀ h g x y j u v z, integrand (h,g) (triple x y j) (triple u v z) =
    A g x u * B (h,g) y v * C h j z
  cont : ∀ k, Continuous fun p : Triple E F J × Triple U V Z ↦ integrand k p.1 p.2
  absolute : ∀ x y, Integrable (fun k ↦ integrand k x y) (dh.prod dg)
  continuous : Continuous fun p : Triple E F J × Triple U V Z ↦
    ∫ k, integrand k p.1 p.2 ∂dh.prod dg

namespace DoubleIntegral

variable (P : Controlled A a) (Q : Controlled B b) (D : Controlled C d)

include P Q D in
theorem exists_of_bounds (hi : DoubleBounds dh dg a b d) :
    Nonempty (DoubleIntegral dh dg A B C) := by
  let P' := P.along (measurable_snd (α := H))
  let D' := D.along (measurable_fst (β := G))
  obtain ⟨T, he, ht, -, hm⟩ := extend_integrand (dg := dh.prod dg)
    (fun k : H × G ↦ tensorPair (A k.2) (B k)) P.hp Q.hp P.hr Q.hr
    (M := fun k ↦ a k.2 * b k) (fun k ↦ mul_nonneg (P.nonneg _) (Q.nonneg _))
    (P'.bound.mul Q.bound)
    (fun x y u v ↦ ((P'.meas x u).mul (Q.meas y v)).aestronglyMeasurable)
  have hb : CoeffBound T (tensorGauge P.hp Q.hp) (tensorGauge P.hr Q.hr)
      (fun k ↦ a k.2 * b k) := by
    intro k x y
    exact (ht k x y).trans_eq (by ring)
  obtain ⟨I⟩ := matrix_integral_of_integrable
    (continuous_tensorGauge P.hp Q.hp) D.hp (continuous_tensorGauge P.hr Q.hr) D.hr
    hb D'.bound (fun k ↦ mul_nonneg (mul_nonneg (P.nonneg _) (Q.nonneg _)) (D.nonneg _))
    (fun x y u v ↦ (hm x u).mul (D'.meas y v).aestronglyMeasurable) hi.both
  refine ⟨⟨I.integrand, ?_, I.cont, I.absolute, I.continuous_form⟩⟩
  intro h g x y j u v z
  rw [triple, triple, I.pure, pureTensor, pureTensor, he]
  rfl

variable (I : DoubleIntegral dh dg A B C)

/-- The common pairing of (7.8). -/
def form := integratePair I.integrand I.absolute

theorem formula (x y j u v z) :
    I.form (triple x y j) (triple u v z) =
      ∫ k, A k.2 x u * B k y v * C k.1 j z ∂dh.prod dg := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k ↦ I.pure k.1 k.2 _ _ _ _ _ _

include I in
theorem integrable (x y j u v z) :
    Integrable (fun k ↦ A k.2 x u * B k y v * C k.1 j z) (dh.prod dg) := by
  exact (I.absolute (triple x y j) (triple u v z)).congr
    (Filter.Eventually.of_forall fun k ↦ I.pure k.1 k.2 _ _ _ _ _ _)

variable [SFinite dh] [SFinite dg]

theorem orders (x y) :
    I.form x y = (∫ h, ∫ g, I.integrand (h,g) x y ∂dg ∂dh) ∧
    I.form x y = (∫ g, ∫ h, I.integrand (h,g) x y ∂dh ∂dg) :=
  ⟨integral_prod _ (I.absolute x y), integral_prod_symm _ (I.absolute x y)⟩

end DoubleIntegral
end BMSZ.Analysis
