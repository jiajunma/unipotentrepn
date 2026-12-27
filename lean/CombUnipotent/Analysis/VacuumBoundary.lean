import CombUnipotent.Analysis.VacuumAxes
import CombUnipotent.Analysis.QuaternionicBoundaryLift
import CombUnipotent.Analysis.LiftGrowth

/-!
# The first and second integrals at the quaternionic endpoint

The first averaged coefficient is tested on the quotient that occurs in
(6.9). Its translated values rule out every bound in Definition 6.9 for
the next step. No injectivity of the map from pure tensors is assumed.
-/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open RankOne QuaternionicBoundary MeasureTheory Real

def radial (c : ℕ) (t r : Coord 1) : ℂ :=
  ∫ x, schrodinger (dilation c t r) 1 (vector (2*c*c)) (vector (2*c*c)) x

theorem radial_eq (c : ℕ) (t r : Coord 1) :
    radial c t r = (kernel (t 0) (r 0) ^ (c*c) : ℝ) :=
  (realized c t r 1).rank_one.trans (one_mul _)

variable {G G' : Type*} [MeasurableSpace G] [MeasurableSpace G']
  {dg : Measure G} {dg' : Measure G'} {C C' : ℝ}
  (T : Cartan (n := 1) dg (middle.jacobian C))
  (S : Cartan (n := 1) dg' (outside.jacobian C'))

theorem inner_strict (hB : 0 < C') (hS : Measurable S.coord) (hne : dg' ≠ 0)
    (t : Coord 1) :
    Integrable (fun y ↦ radial 2 t (S.coord y)) dg' ∧
      0 < (∫ y, radial 2 t (S.coord y) ∂dg').re := by
  have he : (fun y ↦ radial 2 t (S.coord y)) = fun y ↦ (firstTerm S (t 0) y : ℂ) :=
    funext fun _ ↦ radial_eq _ _ _
  rw [he, integral_complex_ofReal, Complex.ofReal_re]
  exact ⟨(first_integrable S hB hS _).ofReal, firstLift_pos S hB hS hne _⟩

variable [SFinite dg] [SFinite dg']

/-- An explicit failure of both the product and the iterated absolute integral. -/
theorem radial_boundary (hC : 0 < C) (hB : 0 < C') (hT : Measurable T.coord)
    (hS : Measurable S.coord) :
    (¬ Integrable (fun a : G × G' ↦
      radial 2 (T.coord a.1) (S.coord a.2) * radial 2 (T.coord a.1) 0) (dg.prod dg')) ∧
    ¬ Integrable (fun g ↦ (∫ y, radial 2 (T.coord g) (S.coord y) ∂dg') *
      radial 2 (T.coord g) 0) dg := by
  refine ⟨double_diverges T S hC hB hT hS (f := fun g y ↦ radial 2 (T.coord g) (S.coord y))
    (h := fun g ↦ radial 2 (T.coord g) 0) (fun g y ↦ ⟨1,norm_one,realized ..⟩)
    (fun g ↦ ⟨1,norm_one,realized ..⟩), ?_⟩
  exact second_phase T S hC hB hT hS (fun g y ↦ radial 2 (T.coord g) (S.coord y))
    (fun g ↦ radial 2 (T.coord g) 0) (fun _ ↦ 1) (fun _ ↦ norm_one)
    (fun _ _ ↦ (realized 2 _ _ 1).rank_one)
    (fun _ ↦ (realized 2 _ _ 1).rank_one_abs norm_one)

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

variable {A : G' → Pairing E U} {B : G' → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C₀ : ℝ} (I : MatrixIntegral dg' A B P Q C₀)
  (x : E) (u : U) (y : F) (v : V) (h₁ : ∀ k, A k x u = 1)

include h₁ in
omit [SFinite dg'] in
theorem survives (hB : 0 < C') (hS : Measurable S.coord) (hne : dg' ≠ 0)
    (hv : ∀ k, CartanValue 2 0 0 (0 : Coord 1) (S.coord k) 1 (B k y v)) :
    I.form.ker.mkQ (pureTensor x y) ≠ 0 ∧ I.form.flip.ker.mkQ (pureTensor u v) ≠ 0 := by
  have he : (fun k ↦ A k x u * B k y v) = fun k ↦ radial 2 0 (S.coord k) := by
    funext k
    rw [h₁, one_mul, (hv k).rank_one, one_mul, radial_eq]
  have hp : 0 < (Pairing.reduce I.form (I.form.ker.mkQ (pureTensor x y))
      (I.form.flip.ker.mkQ (pureTensor u v))).re := by
    rw [Pairing.reduce_mk, I.formula, he]
    exact (inner_strict S hB hS hne _).2
  constructor <;> intro hz <;> simp [hz] at hp

include h₁ in
theorem no_second_bound (hC : 0 < C) (hB : 0 < C') (hT : Measurable T.coord)
    (hS : Measurable S.coord) {Ξ : Coord 1 → ℝ} (hc : HC (2/2) 4 3 Ξ)
    (σ : G → F →L[ℂ] F) (ξ : G → ℂ) (hξ : ∀ g, ‖ξ g‖ = 1)
    (hv : ∀ g k, CartanValue 2 0 0 (T.coord g) (S.coord k) (ξ g) (B k (σ g y) v)) :
    ¬ ∃ η, -1 < η ∧ Nonempty (ReducedBound I.form
      (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ g)) T.coord 2 η Ξ) := by
  rintro ⟨η, hη, ⟨L⟩⟩
  let a := I.form.ker.mkQ (pureTensor x y)
  let b := I.form.flip.ker.mkQ (pureTensor u v)
  apply no_growth T S hC hB hT hS hc hη L.growth
    (mul_nonneg (apply_nonneg L.P a) (apply_nonneg L.Q b))
  intro g
  have h := L.estimate g a b
  dsimp only [a,b] at h
  rw [L.act_mk, Pairing.reduce_mk, CompletedTensor.map_pure,
    ContinuousLinearMap.id_apply, I.formula] at h
  have he (g k) : A k x u * B k (σ g y) v = ξ g * (firstTerm S (T.coord g 0) k : ℂ) := by
    rw [h₁, one_mul]
    exact (hv g k).rank_one
  rw [← first_phase_norm T S hB hS (fun g k ↦ A k x u * B k (σ g y) v) ξ hξ he g]
  exact h

end BMSZ.Analysis.Vacuum
