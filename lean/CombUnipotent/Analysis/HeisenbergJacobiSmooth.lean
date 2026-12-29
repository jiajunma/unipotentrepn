import CombUnipotent.Analysis.HeisenbergJacobi
import CombUnipotent.Analysis.NativeOrbit
import CombUnipotent.Analysis.OpenCellClosureProductSmooth

/-!
# Smooth extensions of a Schrödinger action

Apply the one-parameter implementer theorem to the entire semidirect
product. This covers mixed directions with nonzero Heisenberg components.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Jacobi
open SemidirectProduct OpenCell
open scoped ContDiff
attribute [local instance] topology

variable {l : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  {α : G →* MulAut (Point l)}

/-- Joint continuity and scalar smoothness along every continuous real
one-parameter subgroup, as in the smooth category for classical groups. -/
structure SmoothAction {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (σ : Point l ⋊[α] G →* (F ≃L[ℂ] F)) : Prop where
  joint : Continuous (fun z : (Point l ⋊[α] G) × F ↦ σ z.1 z.2)
  smooth : ∀ p : ℝ → Point l ⋊[α] G, Compact.Direction p → ∀ u (L : F →L[ℂ] ℂ),
    ContDiff ℝ ∞ (fun t ↦ L (σ (p t) u))

theorem SmoothAction.product {F E : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
    [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]
    [T2Space F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : Point l ⋊[α] G →* (F ≃L[ℂ] F)} (h : SmoothAction σ)
    {a : E → Point l ⋊[α] G} (ha : Compact.Extension.Product {p | Compact.Direction p} a)
    (g : Point l ⋊[α] G) (v : F) (L : F →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun x ↦ L (σ (g * a x) v)) :=
  Closure.smooth_product h.joint h.smooth ha g v L

def symmetry (a : Point l ⋊[α] G) : MulAut (Point l) :=
  MulAut.conj a.left * α a.right

theorem symmetry_apply (A : LinearAction α) (a : Point l ⋊[α] G) (x : Parameters l) :
    symmetry a (coordinates l x) = coordinates l (A.matrix a x) := by
  change a.left * α a.right (coordinates l x) * a.left⁻¹ = _
  rw [A.apply,LinearAction.shear_apply]
  rfl

theorem symmetry_covariant (A : LinearAction α) (a : Point l ⋊[α] G) (b : Point l) :
    a * inl b = inl (symmetry a b) * a := by
  obtain ⟨x,rfl⟩ := (coordinates l).surjective b
  rw [symmetry_apply A]
  exact (eq_mul_inv_iff_mul_eq.mp (A.conjugation a x)).symm

variable (A : LinearAction α) (σ : Point l ⋊[α] G →* (Model l ≃L[ℂ] Model l))
  (hσ : σ.comp inl = schrodinger l)
  (hu : ∀ a u v, pairing (σ a u) (σ a v) = pairing u v)

include A in
def implementer (a : Point l ⋊[α] G) : Implementer l where
  op := σ a
  sym := symmetry a
  iso := hu a
  cov b u := by
    have he (c : Point l) (v : Model l) : σ (inl c) v = rho c v := by
      change (σ.comp inl) c v = _
      rw [hσ]
      rfl
    rw [← he,← he]
    change (σ a * σ (inl b)) u = (σ (inl (symmetry a b)) * σ a) u
    rw [← map_mul,← map_mul,symmetry_covariant A]

include A hσ hu in
theorem extension_smooth (hc : Continuous
    (fun z : (Point l ⋊[α] G) × Model l ↦ σ z.1 z.2)) : SmoothAction σ := by
  refine ⟨hc,fun p hp ↦ ?_⟩
  apply implementer_smooth (fun t ↦ implementer A σ hσ hu (p t)) (A.matrix ∘ p)
  · intro u
    change σ (p 0) u = _
    rw [hp.zero,map_one]
    rfl
  · intro t s u
    change σ (p (t+s)) u = σ (p t) (σ (p s) u)
    rw [hp.add,map_mul]
    rfl
  · exact fun u ↦ hc.comp (hp.cont.prodMk (continuous_const (y := u)))
  · exact Compact.OneParam.smooth _ A.matrix_continuous hp
  · exact fun t ↦ symmetry_apply A (p t)

end BMSZ.Analysis.Heisenberg.Jacobi
