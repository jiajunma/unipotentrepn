import CombUnipotent.Analysis.WallHCGrowth
import CombUnipotent.Analysis.SphericalLowerHC

/-! # Sharpness for the first lift with only one ray of upper estimates -/

noncomputable section
namespace BMSZ.Analysis.WallHC
open Real MeasureTheory Principal BMSZ.Analysis.Positive

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B] [MeasurableSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk]
  {D : ANCoordinates B K} {a : Coord 2 → G}

theorem in_chamber {t : ℝ} (ht : 0 ≤ t) : wall t ∈ middle.chamber := by
  constructor
  · intro i j hij
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> simp [wall] at hij ⊢
    exact ht
  · intro i
    left
    change Fin 2 at i
    fin_cases i <;> simp [wall,ht]

theorem Wall.profile (W : Wall D dk 3 (fun t ↦ a (wall t))) :
    Upper (D.profile (R := middle) dk a middle.chamber) :=
  W.upper_profile (fun _ ht ↦ D.profile_mem (R := middle) dk a middle.chamber (in_chamber (zero_le_one.trans ht)))

variable [CompactSpace K] [BorelSpace K] {ι m : Type*}
  [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]

theorem lower_profile (D : ANCoordinates B K) (dk : Measure K) [IsProbabilityMeasure dk]
    (A : Adjoint B K middle a ι m) :
    Lower (D.profile (R := middle) dk a middle.chamber) := by
  intro t
  rw [show (2/2:ℝ) = middle.kind.alpha by norm_num [middle,Kind.alpha,Kind.mult],
    show (4 : ℝ) = middle.kind.beta by norm_num [middle,Kind.beta,Kind.mult],
    show (7 : ℝ) = middle.kind.nu middle.dim by norm_num [middle,Kind.nu,RootDensity.Signature.dim]]
  exact A.profile_lower D dk (Set.Subset.refl _) t

end

theorem transfer {η : ℝ} {Ξ V : Coord 2 → ℝ} (h : Lower Ξ)
    (hv : IsBounded 2 η (reference 0) V) : IsBounded 2 η Ξ V := by
  obtain ⟨C,k,hC,hv⟩ := hv
  refine ⟨C,k,hC,fun t ↦ (hv t).trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · simpa [reference,poly] using h t
  · exact mul_nonneg (mul_nonneg hC.le (invariantPoly_pos _ _).le)
      (rpow_pos_of_pos (psi_pos _ _) _).le

variable {G H J E F U V : Type*} [Group G] [Group H]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup U] [AddCommGroup V]
  [Module ℂ E] [Module ℂ F] [Module ℂ U] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]


variable {K : Type*} [MeasurableSpace H] [MeasurableSpace K]
  {dh : Measure H} {dk : Measure K} [IsProbabilityMeasure dk] {B : ℝ}
  (P : Projection dk) (S : Cartan (n := 1) dh (source.jacobian B))
  {A : H → Pairing E U} {W : G × H → Pairing F V}

/-- Under the indicated compact and oscillator models, the greatest exponent
of the first lift in Definition 6.5 is exactly minus two. -/
theorem sharp (hB : 0 < B) (hS : Measurable S.coord)
    (hm : Measurable (Function.uncurry P.height))
    (hs : HC (2/2) 4 3 P.xi) {Ξ : Coord 2 → ℝ} (hl : Lower Ξ) (hc : Upper Ξ)
    {p₁ : Seminorm ℂ E} {q₁ : Seminorm ℂ U} (hp : Continuous p₁) (hq : Continuous q₁)
    (hA : ∀ h x u, ∃ f g : K → ℂ, (∀ k, ‖f k‖ ≤ p₁ x) ∧ (∀ k, ‖g k‖ ≤ q₁ u) ∧
      A h x u = ∫ k, (P.weight (S.coord h) k : ℂ) * f k * g k ∂dk)
    (ha : ∀ x u, Measurable fun h ↦ A h x u)
    (T : G → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
    (M : Move W 1)
    (D : OscillatorChart J 24 W 2 8 6 (T ∘ Prod.fst) (S.coord ∘ Prod.snd))
    (hw : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (x : E) (u : U) (y : F) (v : V)
    (hx : ∀ h, A h x u = (P.phi (S.coord h) : ℂ))
    (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 2
      (T a.1) (S.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor E F)) (q : Seminorm ℂ (CompletedTensor U V)) (C : ℝ)
      (I : MatrixIntegral dh A (fun h ↦ W (1,h)) p q C), 0 < C ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.left g)) T 2 η Ξ)}
        (-2) := by
  obtain ⟨p,q,C,I,hC,hI⟩ := Principal.sharp P S hB hS hm hs (referenceHC 0)
    hp hq hA ha T he ht M D hw x u y v hx hv hW
  refine ⟨p,q,C,I,hC,?_,?_⟩
  · obtain ⟨L⟩ := hI.1
    exact ⟨{ L with growth := transfer hl L.growth }⟩
  · intro η hη
    by_contra! hgt
    refine hc.no_overconvergence P S I x u y v hx hB hS T M.left ?_ ⟨η,hgt,hη⟩
    intro t ht'
    obtain ⟨g,hg⟩ := ht t ht'
    refine ⟨g,hg,fun h ↦ ?_⟩
    rw [← M.first,← hg]
    exact hv.cartanValue (t := fun a ↦ T a.1) (r := fun a ↦ S.coord a.2) hW (g,h)

end BMSZ.Analysis.WallHC
