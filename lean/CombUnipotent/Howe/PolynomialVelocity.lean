import CombUnipotent.Howe.VacuumCurve
import CombUnipotent.Howe.PolynomialOperators

/-!
# Differentiating a moving creation operator

Only the finite-dimensional space of Heisenberg parameters needs
a basis. The polynomial orbit is tested by arbitrary algebraic
functionals. Its derivative follows from the vacuum derivative and
the exact infinitesimal commutator.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit ClassicalSpace.PolarOrbit.Infinitesimal

theorem finite_product_rule {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] (B : E →ₗ[ℂ] Module.End ℂ F)
    {f : ℂ → E} {g : ℂ → F} {x : E} {y : F}
    (hf : ∀ L : Dual ℂ E, HasDerivAt (fun z ↦ L (f z)) (L x) 0)
    (hg : ∀ L : Dual ℂ F, HasDerivAt (fun z ↦ L (g z)) (L y) 0)
    (L : Dual ℂ F) :
    HasDerivAt (fun z ↦ L (B (f z) (g z))) (L (B x (g 0) + B (f 0) y)) 0 := by
  let b := finBasis ℂ E
  have h (u : E) (v : F) :
      L (B u v) = ∑ i, b.coord i u * L (B (b i) v) := by
    conv => lhs; rw [← b.sum_repr u]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,Module.Basis.coord_apply]
  have he : (fun z ↦ L (B (f z) (g z))) =
      fun z ↦ ∑ i, b.coord i (f z) * L (B (b i) (g z)) := funext fun z ↦ h _ _
  rw [he,map_add,h x (g 0),h (f 0) y,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hf (b.coord i)).mul (hg (L.comp (B (b i))))

variable {V W H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group H] [FiniteDimensional ℂ W] {P : ClassicalSpace W} {t : Cover H P}

/-- The inverse matrix is the bilinear adjoint on the compact complex group. -/
theorem target_velocity {A : P.k} {c : ℂ → H} (hc : Curve t 0 A.val c)
    (f : W →ₗ[ℂ] V) (L : Dual ℂ (W →ₗ[ℂ] V)) :
    HasDerivAt (fun z ↦ L (howeAction (t.rep (c z),1) f)) (L (Fock.lie A.val 0 f)) 0 := by
  let J := (LinearMap.llcomp ℂ W W V f).comp (P.bilAdjoint P)
  have he (k : H) : howeAction (t.rep k,1) f = J (t.rep k).toLinearMap := by
    change _ = f.comp (P.bilAdjoint P (t.rep k).toLinearMap)
    rw [← inv_rep,map_inv]
    rfl
  have ht : P.bilAdjoint P A.val = -A.val := by
    symm
    apply P.bilAdjoint_unique
    intro x y
    rw [LinearMap.neg_apply,map_neg]
    exact eq_neg_of_add_eq_zero_left ((P.mem_k.mp A.prop).1 x y)
  have hu : Fock.lie A.val (0 : Module.End ℂ V) f = J A.val := by
    change _ = f.comp (P.bilAdjoint P A.val)
    rw [ht,lie_apply,LinearMap.zero_comp,zero_sub,LinearMap.comp_neg]
  simp_rw [he,hu]
  exact curve_entry hc (L.comp J)

end BMSZ.AC
