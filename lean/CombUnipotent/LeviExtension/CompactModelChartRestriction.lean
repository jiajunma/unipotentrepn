import CombUnipotent.LeviExtension.CompactModelChart
import CombUnipotent.LeviExtension.CompactModelFunctions
import CombUnipotent.Theory.OperatorAction

/-! # Compact-finite detection on a separating chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Induction
open WavefrontRow.Incidence.Germs
open scoped Classical

variable {G H E F W : Type} [Group G] [Group H]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    {π : G →* (E →L[ℂ] E)} {M : Model H H F W 1 π}
    [TopologicalSpace H] {K : Subgroup H}
    (P : Picture M K)

def chartRestriction : fixed M.δ →ₗ[ℂ] (K → E) :=
  LinearMap.pi fun k ↦ (P.ev k).toLinearMap

theorem chartRestriction_injective : Function.Injective (chartRestriction P) :=
  fun _ _ e ↦ chart_separates P _ _ (congrFun e)

theorem chart_continuous (w : fixed M.δ) : Continuous (chartRestriction P w) :=
  P.continuous_ev.comp ((continuous_const (y := w)).prodMk (continuous_id (X := K)))

theorem chartRestriction_translate
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (w : fixed M.δ) (k : K) :
    chartRestriction P (M.target k w) = fun l ↦ chartRestriction P w (l*k) :=
  funext fun l ↦ chart_translate P hr hb w l k

open Analysis.StarExact.Decay
variable [IsUniformAddGroup E]

theorem chartRestriction_iff
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (w : fixed M.δ) :
    chartRestriction P w ∈ compactCoefficients K E ↔
      w ∈ finiteSpace K.subtype M.target := by
  let U := Submodule.span ℂ (Set.range fun k : K ↦ M.target k w)
  change _ ↔ Module.Finite ℂ U
  constructor
  · rintro ⟨_,V,fv,hv⟩
    have h : U ≤ V.comap (chartRestriction P) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.mem_comap.mpr
        (by rw [chartRestriction_translate P hr hb]; exact hv k)
    let v : U →ₗ[ℂ] V := (chartRestriction P).restrict h
    apply FiniteDimensional.of_injective v
    exact fun _ _ e ↦ Subtype.ext (chartRestriction_injective P (congrArg Subtype.val e))
  · intro f
    refine ⟨chart_continuous P w, U.map (chartRestriction P),Module.Finite.map _ _,fun k ↦ ?_⟩
    exact ⟨_,Submodule.subset_span (Set.mem_range_self k),chartRestriction_translate P hr hb w k⟩

/-- Every value of a compact-finite section lies in the compact-finite
part of the original coefficient representation. -/
theorem chart_value_finite {L : Subgroup G}
    (ι : G →* H) (hi : ∀ l : L, ι l ∈ K)
    (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    {w : fixed M.δ} (hw : w ∈ finiteSpace K.subtype M.target) (k : K) :
    P.ev k w ∈ finiteSpace L.subtype π := by
  obtain ⟨V,hv,hV⟩ := compactCoefficients_value ((chartRestriction_iff P hr hb w).mpr hw)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  change π l (M.fib.ev (P.base k) w.val) ∈ V
  have h : M.fib.ev (P.base (⟨ι l,hi l⟩ * k)) w.val ∈ V := hV _
  rw [hb,Subgroup.coe_mul] at h
  rw [hb,← chart_covariance ι hl]
  exact h

end BMSZ.Theory.LeviExtension
