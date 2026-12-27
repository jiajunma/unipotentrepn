import CombUnipotent.Analysis.StarExactSource

/-!
# The exact sequence with the actual Haar integrals

The assumed exact sequence is on the completed tensor spaces. We
derive injectivity on the integral quotient and determine the map
out of the third space of Hausdorff coinvariants.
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


variable {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [Group G] [MeasurableMul G] [dg.IsMulRightInvariant]

/-- Specialization to the matrix coefficient forms in Theorem 7.12(d).
The smooth dual map is assumed onto on one factor only. The map on
coinvariants is an open quotient, with the kernel shown explicitly. -/
theorem matrix_7_12_d (h : ∀ g x z, C g (i x) z = B g x (r z)) (hr : Function.Surjective r)
    (p₃ : W →L[ℂ] T)
    (hs : Function.Surjective (CompletedTensor.map (ContinuousLinearMap.id ℂ E) p₃))
    (ho : IsOpenMap (CompletedTensor.map (ContinuousLinearMap.id ℂ E) p₃))
    (he : (CompletedTensor.map (ContinuousLinearMap.id ℂ E) p₃).toLinearMap.ker =
      LinearMap.range (CompletedTensor.map (ContinuousLinearMap.id ℂ E) i).toLinearMap)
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
  refine ⟨(integral_dual I J h).carries.continuous
    (CompletedTensor.map (ContinuousLinearMap.id ℂ E) i).continuous,?_⟩
  exact theorem_7_12_d (integral_dual I J h).carries (integral_injective I J h hr)
    (q := q.toLinearMap) q.continuous hs ho he hc
    (fun g ↦ CompletedTensor.map (π g) (σ g)) (fun g ↦ CompletedTensor.map (π g) (ρ g)) hint
    (J.left_invariant π σ hπ hσ)

end BMSZ.Analysis.StarExact
