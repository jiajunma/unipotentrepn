import CombUnipotent.Analysis.HeisenbergSmooth
import CombUnipotent.Analysis.HeisenbergExtension

/-!
# The smooth moderate growth category in JAMS 6.1

The common kernel is specified on any representation by scalar derivatives
in all real directions of the polarization. Thus it can be transported
without selecting any coordinates on the representation space.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg

universe u
variable {l : ℕ} {F : Type u} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
    (π : Point l →* (F ≃L[ℂ] F))

/-- The representation conditions on a given locally convex space.
The topological hypotheses on the space occur in the classification statement. -/
structure InCategory : Prop where
  nonzero : ∃ u : F, u ≠ 0
  joint : Continuous fun z : Parameters l × F ↦ π (coordinates l z.1) z.2
  smooth : Smooth (fun a ↦ (π a).toContinuousLinearMap)
  growth : Moderate (fun a ↦ (π a).toContinuousLinearMap)
  center : ∀ t u, π (Point.mk 0 0 t) u = chi t • u
  irreducible : Positive.Irreducible (fun a ↦ (π a).toLinearEquiv.toLinearMap)

/-- The $-i$ polarization in the frame with second vector $-L$ times the first. -/
def InVacuum (u : F) :=
  ∀ v : Coord l, ∀ L : F →L[ℂ] ℂ,
    deriv (fun t ↦ L (π (qline v t) u)) 0 -
      Complex.I * deriv (fun t ↦ L (π (pline v t) u)) 0 = 0

def VacuumIsLine := ∃ e : F, e ≠ 0 ∧ ∀ u, InVacuum π u ↔ ∃ c : ℂ, u = c • e

theorem schrodinger_category (l : ℕ) : InCategory (schrodinger l) where
  nonzero := ⟨_,vector_nonzero l⟩
  joint := rho_joint
  smooth := rho_smooth
  growth := rho_moderate
  center := rho_center
  irreducible := Heisenberg.irreducible

theorem vacuum_iff (u : Model l) :
    InVacuum (schrodinger l) u ↔ u ∈ vacuumLine l := by
  constructor
  · intro h
    rw [vacuumLine,Submodule.mem_iInf]
    intro j
    apply LinearMap.mem_ker.mpr
    ext x
    change annihilator (axis j) u x = 0
    rw [← infinitesimal]
    exact h _ (OpenCell.Kernel.point x)
  · intro h v L
    rw [vacuumLine_eq,Submodule.mem_span_singleton] at h
    obtain ⟨c,hc⟩ := h
    have hk : annihilator v u = 0 := by rw [← hc,map_smul,vacuum_killed,smul_zero]
    have hq := (ray_test v 0 u L 0).deriv
    have hp := (ray_test 0 v u L 0).deriv
    have eq (t : ℝ) : rayPoint v 0 t = qline v t := by simp [rayPoint,qline]
    have ep (t : ℝ) : rayPoint 0 v t = pline v t := by simp [rayPoint,pline]
    have gq : generator v 0 u = position v u := by
      ext x
      simp [generator,momentum_apply]
    have gp : generator 0 v u = momentum v u := by
      ext x
      simp [generator,position_apply]
    simp only [eq,ep,qline_zero,pline_zero,rho_one,gq,gp] at hq hp
    change deriv (fun t ↦ L (rho (qline v t) u)) 0 -
      Complex.I * deriv (fun t ↦ L (rho (pline v t) u)) 0 = 0
    rw [hq,hp]
    change position v u - Complex.I • momentum v u = 0 at hk
    rw [← smul_eq_mul,← map_smul,← map_sub,hk,map_zero]

theorem schrodinger_vacuum (l : ℕ) : VacuumIsLine (schrodinger l) := by
  refine ⟨_,vector_nonzero l,fun u ↦ ?_⟩
  rw [vacuum_iff,vacuumLine_eq,Submodule.mem_span_singleton]
  simp only [eq_comm]

/-- Topological equivalence, with exact equivariance for all group elements. -/
def Equivalent := ∃ T : Model l ≃L[ℂ] F, ∀ a v, T (rho a v) = π a (T v)

theorem vacuum_transport (h : Equivalent π) : VacuumIsLine π := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨e,he,hv⟩ := schrodinger_vacuum l
  refine ⟨T e,(map_ne_zero_iff _ T.injective).mpr he,fun u ↦ ?_⟩
  obtain ⟨w,rfl⟩ := T.surjective u
  constructor
  · intro h
    have hw : InVacuum (schrodinger l) w := by
      intro v L
      have H := h v (L.comp T.symm.toContinuousLinearMap)
      simp only [← hT,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] at H
      exact H
    obtain ⟨c,rfl⟩ := (hv w).mp hw
    exact ⟨c,map_smul _ _ _⟩
  · rintro ⟨c,h⟩ v L
    rw [← map_smul] at h
    simp_rw [← hT]
    exact ((hv w).mpr ⟨c,T.injective h⟩) v (L.comp T.toContinuousLinearMap)

/-- The classification assertion for arbitrary Fréchet spaces. -/
def StoneVonNeumann (l : ℕ) : Prop :=
  ∀ {F : Type u} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [T2Space F] [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]
    (π : Point l →* (F ≃L[ℂ] F)), InCategory π → Equivalent π

end BMSZ.Analysis.Heisenberg
