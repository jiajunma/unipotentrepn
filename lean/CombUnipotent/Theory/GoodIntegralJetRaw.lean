import CombUnipotent.Theory.GoodIntegralJetPoint

/-! # The seminorms of the smooth compact-open topology before differentiating the action -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional.Profile

variable {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
open scoped ContDiff
open BoundedContinuousFunction

variable {G H E F : Type} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

def sample (w : W) (l : E →L[ℂ] ℂ) (y : H) := l (M.fib.ev y w)

def SmoothSection : Prop :=
  ∀ w : W, ∀ p : Seminorm ℂ E, Continuous p → Regular (fun l : Polar p ↦ sample M w l.ev)

namespace SmoothSection
variable {M} (h : SmoothSection M)

include h in
theorem values (w : W) (l : E →L[ℂ] ℂ) : SmoothValues (sample M w l) := by
  obtain ⟨p,hp,a,rfl⟩ := in_polar l
  exact (h w p hp).values a

include h in
theorem sample_sub (ds : List (Axis H)) (l : E →L[ℂ] ℂ) (y : H) (w v : W) :
    jet ds (sample M (w - v) l) y = jet ds (sample M w l) y - jet ds (sample M v l) y := by
  have e : sample M (w - v) l = fun z ↦ sample M w l z - sample M v l z := by
    funext z
    rw [sample,map_sub,map_sub]
    rfl
  rw [e,jet_sub (h.values w l) (h.values v l)]

def functional (ds : List (Axis H)) (l : E →L[ℂ] ℂ) (y : H) : W →ₗ[ℂ] ℂ where
  toFun w := jet ds (sample M w l) y
  map_add' w v := sub_eq_iff_eq_add.mp
    ((h.sample_sub ds l y (w+v) v).symm.trans (by rw [add_sub_cancel_right]))
  map_smul' c w := by
    have e : sample M (c • w) l = fun z ↦ c * sample M w l z := by
      funext z
      rw [sample,map_smul,map_smul,smul_eq_mul]
      rfl
    rw [e,jet_mul (h.values w l)]
    rfl

variable {K : Type} [TopologicalSpace K] (P : Probe M K)

def bound (i : K × Polar P.p) : Seminorm ℂ W :=
  (normSeminorm ℂ ℂ).comp (h.functional P.directions i.2.ev (P.base i.1))

def norm : Seminorm ℂ W := ⨆ i, h.bound P i

end SmoothSection
end Directional.Profile

end BMSZ.Theory.GoodIntegral
