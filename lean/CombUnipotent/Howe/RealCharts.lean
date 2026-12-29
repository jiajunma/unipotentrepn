import CombUnipotent.Howe.OrderedMatrix
import CombUnipotent.Howe.FixedBound

/-!
# Real coordinates for every native classical group

Use the full real algebra of skew endomorphisms commuting with the
real structure. The matrix quotient distinguishes the projected
entries near one. The same is true on any of the allowed finite covers.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar Analysis.Polar.Lie Analysis.OpenCell.Compact
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

namespace Coordinates

variable {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} (c : Coordinates G B n)

theorem inverse :
    ∃ v : G → Box n, v 1 = 0 ∧ ContinuousAt v 1 ∧
      (∀ᶠ g in 𝓝 1, c.word (v g) = g) ∧
      ∀ (γ : ℝ → G) Y, γ 0 = 1 → HasDerivAt (c.T ∘ γ) Y 0 →
        HasDerivAt (v ∘ γ) (c.P Y) 0 :=
  c.frame.inverse c.cont.continuousAt
    (MatrixBox.cont c.d (fun j ↦ c.dir (axis j))).continuousAt c.zero

def axes : Axes G where
  n := n
  d := c.d
  dir j := c.dir _
  read := c.inverse.choose
  at_one := by
    have h := c.inverse.choose_spec.2.1.tendsto
    rw [c.inverse.choose_spec.1] at h
    exact h
  inverse := c.inverse.choose_spec.2.2.1

end Coordinates

variable {A : ClassicalGroup}

abbrev rank (A : ClassicalGroup) := Module.finrank ℝ (real A.space)

def basis (A : ClassicalGroup) : Box (rank A) ≃ₗ[ℝ] real A.space :=
  (Module.finBasis ℝ (real A.space)).equivFun.symm

def matrixLie (A : ClassicalGroup) : Box (rank A) →L[ℝ] Mat A.V :=
  ((matrices A.space).toLinearMap.comp
    ((real A.space).subtype.comp (basis A).toLinearMap)).toContinuousLinearMap

theorem matrixLie_apply (x : Box (rank A)) :
    matrixLie A x = matrices A.space (basis A x).val := rfl

theorem matrixLie_injective (A : ClassicalGroup) : Function.Injective (matrixLie A) :=
  fun _ _ h ↦ (basis A).injective (Subtype.ext ((matrices A.space).injective h))

theorem real_projection (δ : A.CoverData) :
    ∃ P : Mat A.V →L[ℝ] Box (rank A), (∀ x, P (matrixLie A x) = x) ∧
      ∃ s ∈ 𝓝 (1:A.G), Set.InjOn (P ∘ A.native.represent) s := by
  obtain ⟨p, hp⟩ := (matrixLie A).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (matrixLie_injective A))
  let P := p.toContinuousLinearMap
  have hP (x) : P (matrixLie A x) = x := DFunLike.congr_fun hp x
  have hd (g : A.H) : ∃ x, matrixLie A x = mat A.matrix g - mat A.matrix g⁻¹ := by
    refine ⟨(basis A).symm ⟨_, difference A.matrix g⟩, ?_⟩
    rw [matrixLie_apply, LinearEquiv.apply_symm_apply]
    exact map_sub (matrices A.space) _ _
  obtain ⟨U, ho, h1, hu⟩ := projection_injective (mat A.matrix)
    (mat_cont A.matrix A.native.native) (mat_injective A.matrix) (matrixLie A) P hP hd
  obtain ⟨s, hs, hsi⟩ := Cayley.local_inj (T := A.native.cover.proj) δ.finite
  have hc : Tendsto A.native.cover.proj (𝓝 1) (𝓝 1) := by
    simpa using A.native.cover.cont.tendsto 1
  exact ⟨P, hP, s ∩ A.native.cover.proj ⁻¹' U, inter_mem hs (hc (ho.mem_nhds h1)),
    fun _ hx _ hy h ↦ hsi hx.1 hy.1 (hu hx.2 hy.2 h)⟩

theorem real_lines (δ : A.CoverData) (x : Box (rank A)) :
    ∃ d : ℝ → A.G, Direction d ∧ ∀ t, A.native.represent (d t) = exp (t • matrixLie A x) := by
  let X := basis A x
  let a (t : ℝ) := A.matrix.rep.symm ⟨exEquiv (matrices A.space) (t • X.val),
    ex_real (matrices A.space) ((real A.space).smul_mem t X.property)⟩
  have he (t) : mat A.matrix (a t) = exp (t • matrixLie A x) := by
    change matrices A.space ((A.matrix.rep (a t)).val.toLinearMap) = _
    unfold a
    rw [A.matrix.rep.apply_symm_apply]
    exact (ex_map (matrices A.space) _).trans (congrArg exp (map_smul (matrices A.space) _ _))
  have hc : Continuous a := by
    apply A.native.native.continuous_iff.mpr
    change Continuous (fun t ↦ mat A.matrix (a t))
    simp only [he]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have h0 : a 0 = 1 := by
    apply mat_injective A.matrix
    rw [he, map_one, zero_smul, NormedSpace.exp_zero]
  have ha (s t) : a (s+t) = a s * a t := by
    apply mat_injective A.matrix
    rw [map_mul, he, he, he, add_smul]
    exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)
  obtain ⟨d, hz, hadd, hcont, hd⟩ := A.native.cover.lift_line δ.finite a hc h0 ha
  exact ⟨d, ⟨hcont, hz, hadd⟩, fun t ↦ (congrArg (mat A.matrix) (hd t)).trans (he t)⟩

theorem real_stable (g : A.G) (x : Box (rank A)) :
    A.native.represent g * matrixLie A x * A.native.represent g⁻¹ ∈ Set.range (matrixLie A) := by
  let h := A.native.cover.proj g
  let X := basis A x
  refine ⟨(basis A).symm ⟨_, conjugate A.matrix h⁻¹ X.property⟩, ?_⟩
  rw [matrixLie_apply, LinearEquiv.apply_symm_apply]
  change matrices A.space (op A.matrix h⁻¹⁻¹ * X.val * op A.matrix h⁻¹) =
    _ * _ * mat A.matrix (A.native.cover.proj g⁻¹)
  rw [inv_inv, map_mul, map_mul, map_inv A.native.cover.proj]
  rfl

def coordinates (δ : A.CoverData) : Coordinates A.G (Mat A.V) (rank A) where
  T := A.native.represent
  cont := (mat_cont A.matrix A.native.native).comp A.native.cover.cont
  L := matrixLie A
  P := (real_projection δ).choose
  left := (real_projection δ).choose_spec.1
  local_inj := (real_projection δ).choose_spec.2
  lines := real_lines δ
  stable := real_stable

end BMSZ.Howe.Scale
