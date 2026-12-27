import CombUnipotent.Analysis.SphericalVectorModular

/-!
# The spherical-function interface from a topological factorization G = (AN)K

The compact Jacobian is obtained by right-translating a separated test
function on G. Only unimodularity, the global coordinates and the choices
of Haar measures enter the final spherical-function theorem.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.ANCoordinates
open MeasureTheory MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} (D : ANCoordinates B K)
  [CompactSpace K]

def test (u : B → ℝ) (f : K → ℝ) (x : G) := u (D.β x) * f (D.κ x)

omit [CompactSpace K] in
theorem test_cont {u : B → ℝ} {f : K → ℝ} (hu : Continuous u) (hf : Continuous f) :
    Continuous (D.test u f) := (hu.comp D.cont_β).mul (hf.comp D.cont_κ)

theorem test_support {u : B → ℝ} (hu : HasCompactSupport u) (f : K → ℝ) (g : G) :
    HasCompactSupport (fun x ↦ D.test u f (x*g)) := by
  refine HasCompactSupport.intro (((show IsCompact (tsupport u) from hu).prod
    (isCompact_univ (X := K))).image (show Continuous fun z : B × K ↦
      (z.1 : G) * (z.2 : G) * g⁻¹ by fun_prop)) ?_
  intro x hx
  have h : u (D.β (x*g)) = 0 := by
    by_contra h
    exact hx ⟨(D.β (x*g), D.κ (x*g)), ⟨subset_closure h, Set.mem_univ _⟩, by
      dsimp only
      rw [D.reconstruct, mul_inv_cancel_right]⟩
  simp only [test, h, zero_mul]

variable [SecondCountableTopology K] [SecondCountableTopology B]
  [LocallyCompactSpace B] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace K] [BorelSpace K]
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (db : Measure B) [db.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]
  [IsProbabilityMeasure dk]

include dg db in
theorem jacobian (g : G) (f : K → ℝ) (hf : Continuous f) :
    (∫ k : K, D.weight (k*g)^2 * f (D.κ (k*g)) ∂dk) = ∫ k, f k ∂dk := by
  obtain ⟨u, hs, hp, h₁⟩ := exists_continuous_nonneg_pos (1 : B)
  have hu : 0 < ∫ b, u b ∂db :=
    u.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hp h₁
  obtain ⟨c, hc, h⟩ := D.integral dg db dk
  let F := D.test u f
  have hF : Continuous F := D.test_cont u.continuous hf
  have hS : HasCompactSupport F := by simpa only [mul_one] using D.test_support hs f 1
  have ht := integral_mul_right_eq_self (μ := dg) F g
  rw [h (fun x ↦ F (x*g)) (hF.comp (continuous_id.mul continuous_const)) (D.test_support hs f g),
    h F hF hS, mul_right_inj' hc.ne'] at ht
  have h₀ (k : K) : (∫ b : B, F (b*k) ∂db) = (∫ b, u b ∂db) * f k := by
    simp only [F, test, D.read_β, D.read_κ, integral_mul_const]
  have h₂ (k : K) : (∫ b : B, F (b*k*g) ∂db) =
      (∫ b, u b ∂db) * (D.weight (k*g)^2 * f (D.κ (k*g))) := by
    simp only [F, test, mul_assoc, D.left_β, D.left_κ, integral_mul_const,
      shifted db u u.continuous hs, D.weight_sq]
    ring
  simp only [h₀, h₂, integral_const_mul, mul_right_inj' hu.ne'] at ht
  exact ht

/-- The normalized compact model with no assumed compact Jacobian. -/
def picture : Iwasawa dk where
  κ := D.κ
  j := D.weight
  cont_κ := D.cont_κ
  cont_j := ((modular_continuous db).comp D.cont_β).sqrt
  pos := D.weight_pos
  κK k := by simpa using D.read_κ 1 k
  jK := D.weight_K
  κ_mul := D.κ_mul
  j_mul := D.weight_mul
  jac := D.jacobian dg db dk

/-- The positive spherical function, expressed using only the AN-projection,
the modular character and normalized Haar measure on K. -/
def sphericalFunction (g : G) : ℝ := ∫ k : K, D.weight (k*g) ∂dk

include dg db in
theorem formula [T2Space G] : XiFormula dk (D.sphericalFunction dk) :=
  (D.picture dg db dk).formula

end BMSZ.Analysis.Positive.ANCoordinates
