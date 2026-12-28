import CombUnipotent.Theory.GoodIntegralApplication
import CombUnipotent.Theory.GoodIntegralSuccessive

/-! # The smooth conjugate realizes the same completed Haar integral -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

theorem bar_metric (b : Witness X) : metric (Bar.witness b) = metric b := rfl

theorem bar_coefficient (b : Witness X) (g : A.G) (x y : X.E) :
    coefficient (Bar.witness b) g x y = coefficient b g x y := rfl

theorem compare_dense (b : Witness X) : DenseRange (Bar.compare b) := by
  intro y
  apply closure_mono _ (b.dense y)
  rintro _ ⟨x,rfl⟩
  exact ⟨Bar.toBar x,rfl⟩

def barMap (b : Witness X) (l : ℕ) :
    CompletedTensor (Bar X.E) (Model l) →L[ℂ] CompletedTensor b.U (Model l) :=
  CompletedTensor.map (Bar.compare b) (ContinuousLinearMap.id ℂ _)

theorem bar_dense (b : Witness X) (l : ℕ) : DenseRange (barMap b l) :=
  CompletedTensor.map_denseRange_of_denseRange _ _ (compare_dense b)
    Function.surjective_id.denseRange

theorem bar_conj (b : Witness X) (l : ℕ) (x : CompletedTensor X.E (Model l)) :
    barMap b l (conjMap (Bar.witness b).conjugation conjugation x) =
      conjMap b.conjugation conjugation x := by
  refine CompletedTensor.induct
    (P := fun z ↦ barMap b l (conjMap Bar.toBar conjugation z) =
      conjMap b.conjugation conjugation z) x ?_ ?_ ?_
  · exact isClosed_eq ((barMap b l).continuous.comp (conjMap _ _).continuous)
      (conjMap _ _).continuous
  · intro x y
    rw [conjMap_pure,conjMap_pure,barMap,CompletedTensor.map_pure]
    rfl
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy]

variable (I : T.Integral b) (J : T.Integral (Bar.witness b))

theorem bar_integrand (g : A.G) :
    J.matrix.integrand g =
      (I.matrix.integrand g).compl₂ (barMap b T.l).toLinearMap := by
  apply tensor_ext _ _ (J.matrix.cont g)
  · exact (I.matrix.cont g).comp
      (continuous_fst.prodMk ((barMap b T.l).continuous.comp continuous_snd))
  · intro x y u v
    rw [J.matrix.pure]
    change _ = I.matrix.integrand g (pureTensor x y) (barMap b T.l (pureTensor u v))
    erw [barMap,CompletedTensor.map_pure,I.matrix.pure]
    rfl

theorem bar_form (x y) : J.matrix.form x y = I.matrix.form x (barMap b T.l y) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g ↦ by
    change J.matrix.integrand g x y = _
    rw [bar_integrand I J]
    rfl

end BMSZ.Theory.GoodIntegral
