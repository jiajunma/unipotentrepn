import CombUnipotent.Analysis.StarClosure
import CombUnipotent.Analysis.StarClosureSource

/-!
# Theorem 7.12(d) without an exactness assumption on completed tensors
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

open MeasureTheory
variable {E F U V W Z : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Z]
  {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {A : G → Pairing E F} {B : G → Pairing U V} {C : G → Pairing W Z}
  {p : Seminorm ℂ (CompletedTensor E U)} {q : Seminorm ℂ (CompletedTensor F V)}
  {p' : Seminorm ℂ (CompletedTensor E W)} {q' : Seminorm ℂ (CompletedTensor F Z)}
  {c c' : ℝ} (I : MatrixIntegral dg A B p q c) (J : MatrixIntegral dg A C p' q' c')
  {i : U →L[ℂ] W} {r : Z →L[ℂ] V}


variable [IsTopologicalAddGroup F] [IsTopologicalAddGroup V]

/-- Density of the smooth dual restriction on the original factor
is enough for injectivity on the integral quotient. -/
theorem integral_injective_dense (h : ∀ g x z, C g (i x) z = B g x (r z))
    (hr : DenseRange r) : Function.Injective (integral_dual I J h).carries.map := by
  exact (integral_dual I J h).injective_of_dense
    (fun x ↦ I.continuous_form.comp (continuous_const.prodMk continuous_id))
    (CompletedTensor.map_denseRange_of_denseRange (ContinuousLinearMap.id ℂ F) r
      denseRange_id hr)

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [Group G] [MeasurableMul G] [dg.IsMulRightInvariant]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup W] [IsTopologicalAddGroup T]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ W] [ContinuousConstSMul ℂ T]
  [FirstCountableTopology E] [FirstCountableTopology W]

/-- The exact data now concern only the original factors, with closed
image required solely on the middle integral quotient. -/
theorem matrix_7_12_d_factors (h : ∀ g x z, C g (i x) z = B g x (r z)) (hr : DenseRange r)
    (p₃ : W →L[ℂ] T) (hs : Function.Surjective p₃) (ho : IsOpenMap p₃) (he : p₃.ker = i.range)
    (hc : IsClosed (LinearMap.range (integral_dual I J h).carries.map : Set (Star J.form)))
    (π : G → E →L[ℂ] E) (σ : G → W →L[ℂ] W) (ρ : G → T →L[ℂ] T)
    (hp : ∀ g w, p₃ (σ g w) = ρ g (p₃ w))
    (hπ : ∀ g g' x y, A g (π g' x) y = A (g * g') x y)
    (hσ : ∀ g g' x y, C g (σ g' x) y = C (g * g') x y) :
    let d := (integral_dual I J h).carries
    let q := CompletedTensor.map (ContinuousLinearMap.id ℂ E) p₃
    let R := relations (fun g ↦ CompletedTensor.map (π g) (ρ g))
    Continuous d.map ∧ Function.Injective d.map ∧
      LinearMap.ker (LinearMap.range d.map).mkQ = LinearMap.range d.map ∧
      Function.Surjective (LinearMap.range d.map).mkQ ∧
      ∃ D : (CompletedTensor E T ⧸ R) →L[ℂ] d.Cok, Function.Surjective D ∧ IsOpenMap D ∧
        (∀ u, D (R.mkQ (q u)) = d.raw u) ∧
        (∀ w, D (R.mkQ w) = 0 ↔ w ∈ J.form.ker.map q.toLinearMap) ∧
        (Function.Injective D ↔ J.form.ker.map q.toLinearMap = R) := by
  let q := CompletedTensor.map (ContinuousLinearMap.id ℂ E) p₃
  have hint (g : G) (u : CompletedTensor E W) :
      q (CompletedTensor.map (π g) (σ g) u) = CompletedTensor.map (π g) (ρ g) (q u) := by
    have hq : q.comp (CompletedTensor.map (π g) (σ g)) =
        (CompletedTensor.map (π g) (ρ g)).comp q := by
      apply CompletedTensor.ext
      intro x y
      simp [q,hp]
    exact DFunLike.congr_fun hq u
  obtain ⟨hq,hqs⟩ := CompletedTensor.map_open_surjective (ContinuousLinearMap.id ℂ E)
    p₃ Function.surjective_id hs (fun s h ↦ by simpa) ho
  have hk : q.toLinearMap.ker =
      (CompletedTensor.map (ContinuousLinearMap.id ℂ E) i).toLinearMap.range.topologicalClosure :=
    StarClosure.tensor_kernel i p₃ hs ho he
  obtain ⟨hinj,hker,hsurj⟩ := (integral_dual I J h).carries.short_exact
    (integral_injective_dense I J h hr)
  refine ⟨(integral_dual I J h).carries.continuous
    (CompletedTensor.map (ContinuousLinearMap.id ℂ E) i).continuous,hinj,hker,hsurj,?_⟩
  exact theorem_7_12_d_closure (integral_dual I J h).carries
    (q := q.toLinearMap) q.continuous hqs hq hk hc
    (fun g ↦ CompletedTensor.map (π g) (σ g)) (fun g ↦ CompletedTensor.map (π g) (ρ g)) hint
    (J.left_invariant π σ hπ hσ)

end BMSZ.Analysis.StarExact
