import CombUnipotent.Analysis.WallHCSpherical
import CombUnipotent.Analysis.PrincipalConclusion

/-!
# A one-wall Harish-Chandra test for the obstruction before (10.4)
-/

noncomputable section
namespace BMSZ.Analysis.WallHC
open Real MeasureTheory Principal BMSZ.Analysis.Positive

/-- Only the bound on the indicated ray is required. -/
def Upper (Ξ : Coord 2 → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 1 ≤ t → Ξ (wall t) ≤ A * (1+t)^3 * exp (-7*t)

/-- A global lower bound suffices for the endpoint exponent. -/
def Lower (Ξ : Coord 2 → ℝ) : Prop :=
  ∀ x, exp (-rho (2/2) 4 7 x) ≤ Ξ x

def reference (k : ℕ) (x : Coord 2) : ℝ := poly k x * exp (-rho (2/2) 4 7 x)

def referenceHC (k : ℕ) : HC (2/2) 4 7 (reference k) where
  pos x := by have := mass_nonneg x; unfold reference poly; positivity
  C := 1
  hC := one_pos
  k := k
  upper x := by simp [reference]
  lower x := by
    rw [one_mul,reference]
    exact le_mul_of_one_le_left (exp_pos _).le
      (one_le_pow₀ (by linarith [mass_nonneg x] : 1 ≤ 1 + mass x))

variable {Ξ : Coord 2 → ℝ}

theorem Upper.wall_growth (h : Upper Ξ) {η : ℝ} (he : -2 < η) {V : Coord 2 → ℝ}
    (hv : IsBounded 2 η Ξ V) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    ¬ ∀ t : ℝ, 1 ≤ t → d * exp (-5*t) ≤ b * V (wall t) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨C,k,hC,hv⟩ := hv
  let U (x : Coord 2) := C*A * invariantPoly k x * psi 2 x ^ η * reference 3 x
  have hu : IsBounded 2 η (reference 3) U := ⟨_,k,mul_pos hC hA,fun _ ↦ le_rfl⟩
  intro hv'
  refine Principal.wall_growth (referenceHC 3) he hu hd hb fun t ht ↦ ?_
  apply (hv' t ht).trans
  apply mul_le_mul_of_nonneg_left _ hb
  have hr : Ξ (wall t) ≤ A * reference 3 (wall t) := by
    simpa only [reference,poly,rho,wall_mass,wall_moment,abs_of_nonneg (zero_le_one.trans ht),
      show (2:ℝ)/2 = 1 by norm_num,one_mul,mul_zero,sub_zero,neg_mul,mul_assoc] using h t ht
  have hp := rpow_pos_of_pos (psi_pos 2 (wall t)) η
  refine ((hv _).trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg (mul_nonneg hC.le (invariantPoly_pos k _).le) hp.le))).trans_eq ?_
  unfold U
  ring

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B] [MeasurableSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk]
  {D : ANCoordinates B K} {a : ℝ → G}

theorem Wall.upper_profile (W : Wall D dk 3 a)
    (he : ∀ t, 1 ≤ t → Ξ (wall t) = D.sphericalFunction dk (a t)) : Upper Ξ :=
  ⟨_,W.toLaw.constant_pos,fun t ht ↦ (he t ht).trans_le (W.sp (zero_le_one.trans ht))⟩

end

section
variable {G H K : Type*} [MeasurableSpace H] [MeasurableSpace K]
  {dh : Measure H} {dk : Measure K} [IsProbabilityMeasure dk] {B : ℝ}
  (P : Projection dk) (S : Cartan (n := 1) dh (source.jacobian B))
  {E F U V : Type*}
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  {A : H → Pairing E U} {W : H → Pairing F V}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dh A W p q C)

/-- No lower or off-wall upper bound for the middle group is used here. -/
theorem Upper.no_overconvergence (hc : Upper Ξ)
    (x : E) (u : U) (y : F) (v : V) (hx : ∀ h, A h x u = (P.phi (S.coord h) : ℂ))
    (hB : 0 < B) (hS : Measurable S.coord) (T : G → Coord 2) (σ : G → F →L[ℂ] F)
    (ha : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t ∧ ∀ h,
      Vacuum.CartanValue 2 0 2 (wall t) (S.coord h) 1 (W h (σ g y) v)) :
    ¬ ∃ η, -2 < η ∧ Nonempty (ReducedBound I.form
      (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (σ g)) T 2 η Ξ) := by
  rintro ⟨η,hη,⟨L⟩⟩
  let a := I.form.ker.mkQ (pureTensor x y)
  let b := I.form.flip.ker.mkQ (pureTensor u v)
  apply hc.wall_growth hη L.growth (d := B/4^5 * exp (-11)) (by positivity)
    (mul_nonneg (apply_nonneg L.P a) (apply_nonneg L.Q b))
  intro t ht
  obtain ⟨g,hg,hy⟩ := ha t ht
  have h := L.estimate g a b
  dsimp only [a,b] at h
  rw [L.act_mk,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,hg] at h
  exact (quotient_lower P S I x u y v hx hB hS ht (σ g) hy).trans h

end
end BMSZ.Analysis.WallHC
