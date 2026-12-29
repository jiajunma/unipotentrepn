import CombUnipotent.Analysis.NativeMatchingDensity
import CombUnipotent.Analysis.NativePositive

/-! # Pullback to the common domain commutes with the completed integral -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching
open MeasureTheory Symplectic

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {F : Form E} {J : Pairing E V} {G : Type} [Group G]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (V →L[ℂ] V)}
  (b : QuotientDual.Paired π σ J) (U : UnitaryForm (fun g ↦ π g) F)

def restricted (F : Form E) (J : Pairing E V) := J.comp (first F J).toLinearMap

theorem restricted_unitary : UnitaryForm (fun g ↦ action b U g)
    (realize (restricted F J) (second F J)) := by
  have he (x y) : realize (restricted F J) (second F J) x y =
      F (first F J x) (first F J y) := (represents F J x _).symm
  constructor
  · simp_rw [he]
    exact U.continuous.comp
      (((first F J).continuous.comp continuous_fst).prodMk
        ((first F J).continuous.comp continuous_snd))
  · intro x y
    rw [he,he,U.hermitian]
  · intro x hx
    rw [he]
    exact U.positive _ (fun h ↦ hx (first_injective b (h.trans (map_zero _).symm)))
  intro g x y
  rw [he, he, first_action, first_action, U.invariant]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup V] [MeasurableSpace G] {T R : Type}
  [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [AddCommGroup R] [Module ℂ R] [TopologicalSpace R]
  {dg : Measure G} {B : G → Pairing T R}
  {p : Seminorm ℂ (CompletedTensor E T)} {q : Seminorm ℂ (CompletedTensor V R)} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) B p q c)

def tensor (F : Form E) (J : Pairing E V) (T : Type)
    [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] :
    CompletedTensor (domain F J) T →L[ℂ] CompletedTensor E T :=
  CompletedTensor.map (first F J) (ContinuousLinearMap.id ℂ T)

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup V] in
@[simp] theorem tensor_pure (x : domain F J) (y : T) :
    tensor F J T (pureTensor x y) = pureTensor (first F J x) y :=
  CompletedTensor.map_pure _ _ _ _

def pull : MatrixIntegral dg (coefficients (action b U) (restricted F J)) B
    (p.comp (tensor F J T).toLinearMap) q c where
  integrand g := (I.integrand g).comp (tensor F J T).toLinearMap
  pure g x y v t := by
    change I.integrand g (tensor F J T (pureTensor x y)) (pureTensor v t) = _
    rw [tensor_pure, I.pure]
    rfl
  cont g := (I.cont g).comp
    (((tensor F J T).continuous.comp continuous_fst).prodMk continuous_snd)
  absolute x y := I.absolute (tensor F J T x) y
  bound x y := I.bound (tensor F J T x) y
  left := I.left.comp (tensor F J T).continuous
  right := I.right

theorem pull_form (x : CompletedTensor (domain F J) T) (y : CompletedTensor V R) :
    (pull b U I).form x y = I.form (tensor F J T x) y := rfl

end BMSZ.Analysis.Positive.Matching
