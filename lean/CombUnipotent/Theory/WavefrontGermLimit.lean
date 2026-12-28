import CombUnipotent.Theory.WavefrontGermNegligible

/-! # The normalized induction character on shrinking exponential tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {p : CharacterSpace.Parabolic L G} {A : Tests C p.source} {B : Tests C p.target}
    {hp : Isotropic C P} {ν : Measure (Vertical C P)} {b : ℕ}
variable (W : Coordinates hp ν p A B) (H : Haar ν b)
    {φ ψ : SchwartzMap (Chart V) ℂ} {π : Action L} {ρ : Action G}

def value {X : CharacterSpace G} (B : Tests C X) (ρ : Action G)
    (r : ℕ) (φ : SchwartzMap (Chart V) ℂ) (t : ℝ) : ℝ :=
  (((t : ℂ)^r)⁻¹ * X.trace ρ (B.test φ t)).re

include H in
theorem Coordinates.limit (e : Related hp ν φ ψ)
    (hπ : Regular p.source π (Function.support W.J))
    (h : p.Formula) (m : (π,ρ) ∈ p.models) (a : ℕ) :
    Tendsto (fun t : ℝ ↦ value B ρ (a+b) φ t - value A π a ψ t)
      (𝓝[>] 0) (𝓝 0) := by
  have he := (W.negligible H e hπ (a+b)).re
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [value,difference,map_sub,map_smul,smul_eq_mul,← h π ρ m,← Complex.sub_re]
  apply congrArg Complex.re
  rw [pow_add]
  field_simp

end BMSZ.Theory.WavefrontRow.Incidence.Germs
