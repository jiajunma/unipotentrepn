import CombUnipotent.Analysis.Positive
import CombUnipotent.Analysis.PositiveModel
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# The nonzero Rallis quotient of Lemma 7.10

A nonnegative smooth bump equal to one at zero works for every element of the
source group, since every linear substitution fixes zero. This supplies a real
Schwartz test vector without assuming existence of a positive Gaussian.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Topology
open scoped SchwartzMap

/-- In Lemma 7.9(b) the split even orthogonal target uses the linear symplectic
source also when the intermediate group of the double lift is metaplectic. -/
def source (s : Kind) : Kind := if s = .M then .C else s

/-- The second family in part (d) has dimension k-2. -/
def Member (s : Kind) (k d : ℕ) : Prop := d = k ∨ (s = .Cstar ∧ d + 2 = k)

theorem margin {s : Kind} {k d : ℕ} (h : Member s k d) :
    (source s).nu d + (source s).extra - s.doubled k < -(source s).nu d := by
  rcases h with rfl | ⟨rfl,rfl⟩
  · have ho := s.doubled_over d
    cases s <;> simp [source,Kind.doubled,Kind.nu,Kind.extra] at ho ⊢ <;> linarith
  · simp [source,Kind.doubled,Kind.nu,Kind.extra]
    linarith

variable {G : Type*} [MeasurableSpace G] {dg : Measure G} {l n d k : ℕ} {s : Kind}

def bump (l : ℕ) : ContDiffBump (0 : Coord l) := ⟨1,2,by norm_num,by norm_num⟩

def test (l : ℕ) : 𝓢(Coord l, ℝ) :=
  (bump l).hasCompactSupport.toSchwartzMap (bump l).contDiff

theorem test_zero (l : ℕ) : test l 0 = 1 :=
  (bump l).one_of_mem_closedBall (Metric.mem_closedBall_self (bump l).rIn_pos.le)

/-- Diagonal coefficient for the pullback action in the Schrödinger model. -/
def diagonal (a : G → Coord l →L[ℝ] Coord l) (φ : 𝓢(Coord l, ℝ)) (g : G) : ℝ :=
  ∫ x, φ (a g x) * φ x

omit [MeasurableSpace G] in
theorem test_positive (a : G → Coord l →L[ℝ] Coord l) (g : G) :
    0 < diagonal a (test l) g := by
  have hc : Continuous (fun x ↦ test l (a g x) * test l x) :=
    ((test l).continuous.comp (a g).continuous).mul (test l).continuous
  have hs : HasCompactSupport (fun x ↦ test l (a g x) * test l x) :=
    (bump l).hasCompactSupport.mul_left (f := fun x ↦ test l (a g x))
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
    (hc.integrable_of_hasCompactSupport hs)
    (fun _ ↦ mul_nonneg (bump l).nonneg (bump l).nonneg) (by simp [test_zero])

/-- Positivity on the full support of a nonzero measure forces a positive integral. -/
theorem integral_positive {f : G → ℝ} (hg : dg ≠ 0) (hf : Integrable f dg)
    (hp : ∀ g, 0 < f g) : 0 < ∫ g, f g ∂dg := by
  rw [integral_pos_iff_support_of_nonneg (fun g ↦ (hp g).le) hf,
    Set.eq_univ_of_forall (show ∀ g, g ∈ Function.support f from fun g ↦ (hp g).ne')]
  exact Measure.measure_univ_pos.mpr hg

omit [MeasurableSpace G] in
/-- Supply the bound for the Rallis test directly from the oscillator normal form. -/
theorem diagonal_model {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (a : G → Coord l →L[ℝ] Coord l) (φ : 𝓢(Coord l, ℝ)) {t : G → Coord n}
    (A : K → Model l →ₗ[ℝ] Model l) (hc : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (u v : Model l) (hf : ∀ g, InModel A u v (source s).mult d (s.doubled k)
      (t g) (0 : Coord 0) (diagonal a φ g)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖diagonal a φ g‖ ≤
      C * Real.exp (-((source s).mult / 2) * s.doubled k * mass (t g)) := by
  simpa only [Complex.norm_real] using normal A hc u v hf

/-- The normal form of the Schrödinger realization for the trivial input and the
one-group oscillator estimate. The measure must be nonzero, as is a Haar measure. -/
structure Rallis (dg : Measure G) (s : Kind) (n k d l : ℕ) where
  member : Member s k d
  nonzero : dg ≠ 0
  a : G → Coord l →L[ℝ] Coord l
  measurable : Measurable fun z : G × Coord l ↦ a z.1 z.2
  Ξ : Coord n → ℝ
  J : Coord n → ℝ
  T : Cartan dg J
  Y : Density ((source s).mult / 2) (source s).beta ((source s).nu d) J
  H : HC ((source s).mult / 2) (source s).beta ((source s).nu d) Ξ
  oscillator : ∀ φ : 𝓢(Coord l, ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖diagonal a φ g‖ ≤
    C * Real.exp (-((source s).mult / 2) * s.doubled k * mass (T.coord g))

namespace Rallis

variable (R : Rallis dg s n k d l)

/-- The trivial representation has the required bound with strict margin. -/
theorem overconvergent :
    ∃ μ : ℝ, (source s).nu d + (source s).extra - s.doubled k < μ ∧
      IsBounded (source s).mult μ R.Ξ (fun _ ↦ 1) :=
  ⟨_, margin R.member, trivial_bounded (Data.mult_pos _).le (Kind.beta_pos _).le R.H⟩

theorem integrable (φ : 𝓢(Coord l, ℝ)) : Integrable (diagonal R.a φ) dg := by
  have hm : StronglyMeasurable (diagonal R.a φ) :=
    StronglyMeasurable.integral_prod_right (f := fun g x ↦ φ (R.a g x) * φ x)
      (((φ.continuous.measurable.comp R.measurable).mul
        (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable)
  obtain ⟨C,hC,hφ⟩ := R.oscillator φ
  obtain ⟨μ,hover,hu⟩ := R.overconvergent
  have he : 0 ≤ (source s).extra := by cases source s <;> norm_num [Kind.extra]
  exact haar_one R.T R.Y R.H (Data.mult_pos _) (Kind.beta_pos _).le hu
    (M := s.doubled k) (by linarith) _ hm.aestronglyMeasurable hC
    (fun g ↦ by simpa only [mul_one] using hφ g)

/-- The group integral in Lemma 7.10 is strictly positive, hence nonzero. -/
theorem positive : 0 < ∫ g, diagonal R.a (test l) g ∂dg :=
  integral_positive R.nonzero (R.integrable _) (test_positive _)

end Rallis
variable {E V L : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {A : Form E}

/-- The kernel quotient (6.9) has a closed zero singleton, by continuity of (6.8). -/
theorem closed_zero (hc : Continuous fun z : E × E ↦ A z.1 z.2) :
    IsClosed ({0} : Set (E ⧸ A.ker)) := by
  apply A.ker.isQuotientMap_mkQ.isCoinducing.isClosed_preimage.mp
  have he : A.ker.mkQ ⁻¹' ({0} : Set (E ⧸ A.ker)) = ⋂ y, {x | A x y = 0} := by
    ext x
    change Submodule.Quotient.mk x = (0 : E ⧸ A.ker) ↔ _
    simp only [Submodule.Quotient.mk_eq_zero,LinearMap.mem_ker,LinearMap.ext_iff,
      LinearMap.zero_apply,Set.mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter (fun y ↦ isClosed_eq
    (hc.comp (continuous_id.prodMk continuous_const)) continuous_const)

/-- Topological irreducibility as used in Lemma 7.9(e). -/
def Irreducible (ρ : L → V →ₗ[ℂ] V) : Prop :=
  ∀ S : Submodule ℂ V, IsClosed (S : Set V) →
    (∀ g x, x ∈ S → ρ g x ∈ S) → S = ⊥ ∨ S = ⊤

/-- A nonzero diagonal forces the quotient morphism of Proposition 6.12 to be an
isomorphism when the full lift is irreducible. -/
theorem quotient_equiv (hc : Continuous fun z : E × E ↦ A z.1 z.2)
    (hn : ∃ x, A x x ≠ 0) (ρ : L → V →ₗ[ℂ] V)
    (σ : L → (E ⧸ A.ker) →ₗ[ℂ] (E ⧸ A.ker)) (hirr : Irreducible ρ)
    (q : V →ₗ[ℂ] (E ⧸ A.ker)) (hq : IsQuotientMap q)
    (hi : ∀ g x, q (ρ g x) = σ g (q x)) :
    ∃ e : V ≃L[ℂ] (E ⧸ A.ker), (∀ x, e x = q x) ∧ ∀ g x, e (ρ g x) = σ g (e x) := by
  have hz : IsClosed (q.ker : Set V) := (closed_zero hc).preimage hq.continuous
  have hs (g : L) (x : V) (hx : x ∈ q.ker) : ρ g x ∈ q.ker := by
    rw [LinearMap.mem_ker,hi,LinearMap.mem_ker.mp hx,map_zero]
  have hk : q.ker = ⊥ := by
    rcases hirr q.ker hz hs with hb | ht
    · exact hb
    obtain ⟨x,hx⟩ := hn
    obtain ⟨v,hv⟩ := hq.surjective (A.ker.mkQ x)
    have hx' : x ∈ A.ker := (Submodule.Quotient.mk_eq_zero A.ker).mp
      (hv.symm.trans (LinearMap.mem_ker.mp (show v ∈ q.ker by rw [ht]; trivial)))
    exact (hx (by rw [LinearMap.mem_ker.mp hx',LinearMap.zero_apply])).elim
  let e := LinearEquiv.ofBijective q ⟨LinearMap.ker_eq_bot.mp hk,hq.surjective⟩
  have he : Continuous e.symm := by
    rw [hq.continuous_iff]
    change Continuous (e.symm ∘ e)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact continuous_id
  exact ⟨⟨e,hq.continuous,he⟩,fun _ ↦ rfl,hi⟩

namespace Rallis
variable (R : Rallis dg s n k d l)

omit [TopologicalSpace E] in
/-- The integral (6.7) evaluated on the real Schwartz model is nonzero. -/
theorem nonzero_form (ι : 𝓢(Coord l, ℝ) → E)
    (ha : ∀ φ, A (ι φ) (ι φ) = ∫ g, (diagonal R.a φ g : ℂ) ∂dg) :
    ∃ x, A x x ≠ 0 := by
  refine ⟨ι (test l),?_⟩
  rw [ha,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr R.positive.ne'

/-- Lemma 7.10, including the lower dimensional quotient of Lemma 7.9(d). -/
theorem lemma_7_10 (ι : 𝓢(Coord l, ℝ) → E)
    (ha : ∀ φ, A (ι φ) (ι φ) = ∫ g, (diagonal R.a φ g : ℂ) ∂dg)
    (hc : Continuous fun z : E × E ↦ A z.1 z.2) (ρ : L → V →ₗ[ℂ] V)
    (σ : L → (E ⧸ A.ker) →ₗ[ℂ] (E ⧸ A.ker)) (hirr : Irreducible ρ)
    (q : V →ₗ[ℂ] (E ⧸ A.ker)) (hq : IsQuotientMap q)
    (hi : ∀ g x, q (ρ g x) = σ g (q x)) :
    (∃ μ : ℝ, (source s).nu d + (source s).extra - s.doubled k < μ ∧
      IsBounded (source s).mult μ R.Ξ (fun _ ↦ 1)) ∧
    ∃ e : V ≃L[ℂ] (E ⧸ A.ker), (∀ x, e x = q x) ∧ ∀ g x, e (ρ g x) = σ g (e x) :=
  ⟨R.overconvergent,quotient_equiv hc (R.nonzero_form ι ha) ρ σ hirr q hq hi⟩

end Rallis
end BMSZ.Analysis.Positive
