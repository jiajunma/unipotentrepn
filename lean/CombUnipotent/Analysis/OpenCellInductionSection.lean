import CombUnipotent.Analysis.OpenCellInductionNormalize

/-!
# Evaluation and the continuous section of the averaging map

The kernel theorem identifies the completed tensor product with a space
of vector-valued Schwartz sections. Multiplication by a normalized
compact cutoff in that space gives a continuous right inverse.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet Filter
open scoped Topology

section
variable {Z W : Type*} [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]

/-- Translate the continuous section to a section through an arbitrary point. -/
theorem open_of_section (T : Z →L[ℂ] W) (S : W →L[ℂ] Z) (h : ∀ w, T (S w) = w) :
    IsOpenMap T ∧ Function.Surjective T := by
  refine ⟨isOpenMap_iff_nhds_le.mpr (fun z ↦ ?_),fun w ↦ ⟨S w,h w⟩⟩
  let f := fun w ↦ z + S (w - T z)
  have hc : Continuous f := continuous_const.add (S.continuous.comp (continuous_id.sub continuous_const))
  have he : f (T z) = z := by simp [f]
  have ht : Tendsto f (𝓝 (T z)) (𝓝 z) := by simpa only [he] using hc.tendsto (T z)
  have heq : T ∘ f = id := by
    funext w
    simp [f,h]
  have hm := Filter.map_mono (m := T) (show Filter.map f (𝓝 (T z)) ≤ 𝓝 z from ht)
  simpa only [Filter.map_map,heq,Filter.map_id] using hm

end

variable {G Y E Z W : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {δ : G →* (W →L[ℂ] W)} {ι : Z →L[ℂ] W}

/-- Evaluation on the section model separates points. The action includes
the normalizing character in the original formula. -/
structure Fibers (δ : G →* (W →L[ℂ] W)) (a : G → Y → Y) (σ : G → E →L[ℂ] E) where
  ev : Y → W →L[ℂ] E
  separate : ∀ w w', (∀ y, ev y w = ev y w') → w = w'
  action : ∀ g y w, ev y (δ g w) = σ g (ev (a g y) w)

variable {a : G → Y → Y} {σ : G → E →L[ℂ] E}
  (M : Fibers δ a σ) {κ : Y → ℝ}

/-- Geometric inputs for cutoff multiplication. The map e identifies the
completed tensor with the vector-valued Schwartz model P. -/
structure Multiplier (M : Fibers δ a σ) (ι : Z →L[ℂ] W) (κ : Y → ℝ)
    (P : Type*) [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] where
  e : Z ≃L[ℂ] P
  sections : P →L[ℂ] W
  restrict : ∀ z, sections (e z) = ι z
  mul : fixed δ →L[ℂ] P
  eval : ∀ w y, M.ev y (sections (mul w)) = (κ y : ℂ) • M.ev y w.val

namespace Multiplier

variable {M : Fibers δ a σ} {P : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  (m : Multiplier M ι κ P)

def lift : fixed δ →L[ℂ] Z := m.e.symm.toContinuousLinearMap.comp m.mul

omit [IsTopologicalAddGroup Z] in
theorem lift_eval (w : fixed δ) (y : Y) :
    M.ev y (ι (m.lift w)) = (κ y : ℂ) • M.ev y w.val := by
  change M.ev y (ι (m.e.symm (m.mul w))) = _
  rw [← m.restrict,m.e.apply_symm_apply,m.eval]

end Multiplier

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G]
  [μ.IsMulLeftInvariant] [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  (c : Control μ (fun g ↦ (δ g).comp ι))

theorem Fibers.evaluate (z : Z) (y : Y) :
    Represents μ (fun g ↦ σ g (M.ev (a g y) (ι z))) (M.ev y (xi c z).val) := by
  have h := (c.represents z).map (M.ev y)
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply,M.action] at h
  exact h

namespace Multiplier

variable {M : Fibers δ a σ} {P : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
  (m : Multiplier M ι κ P) [PolynormableSpace ℂ E] [T2Space E]

theorem right_inverse (hn : ∀ y, (∫ g, κ (a g y) ∂μ) = 1) (w : fixed δ) :
    xi c (m.lift w) = w := by
  apply Subtype.ext
  apply M.separate
  intro y
  have h := M.evaluate c (m.lift w) y
  have he (g : G) : σ g (M.ev (a g y) (ι (m.lift w))) =
      (κ (a g y) : ℂ) • M.ev y w.val := by
    rw [m.lift_eval,map_smul,← M.action,w.prop g]
  apply h.unique
  intro L
  refine ⟨(h L).1,?_⟩
  simp only [he,map_smul,smul_eq_mul,integral_mul_const,integral_complex_ofReal,hn,
    Complex.ofReal_one,one_mul]

include m in
theorem open_surjective (hn : ∀ y, (∫ g, κ (a g y) ∂μ) = 1) :
    IsOpenMap (xi c) ∧ Function.Surjective (xi c) :=
  open_of_section _ m.lift (m.right_inverse c hn)

end Multiplier
end BMSZ.Analysis.OpenCell.Induction
