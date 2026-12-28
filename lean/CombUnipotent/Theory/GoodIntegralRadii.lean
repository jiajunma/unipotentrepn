import CombUnipotent.Theory.GoodIntegralCompactLimit
import CombUnipotent.Theory.GoodIntegralStability

/-! # Successive choices of Cartan cutoffs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

variable {xs : DualPart} {n : ℕ}

/-- First fix a sufficiently large outer radius. Each of the deeper
bounds can depend on every outer radius already fixed. -/
def stages : DualPart → Filter (List ℝ)
  | [] => pure []
  | _ :: ys => (atTop : Filter ℝ).bind (fun r ↦ (stages ys).map (List.cons r))

theorem next_stage (P : List ℝ → Prop) :
    (∀ᶠ rs in stages (n :: xs), P rs) ↔
      ∀ᶠ r : ℝ in atTop, ∀ᶠ rs in stages xs, P (r :: rs) := by
  rw [stages,eventually_bind]
  simp only [eventually_map]

theorem stages_nonempty (xs : DualPart) : (stages xs).NeBot := by
  induction xs with
  | nil => rw [stages]; infer_instance
  | cons n xs ih =>
    constructor
    intro he
    have hz : ∀ᶠ _ in stages (n :: xs), False := by simp [he]
    obtain ⟨_,h⟩ := (next_stage _ |>.mp hz).exists
    exact h.exists.choose_spec

theorem valid_radii (xs : DualPart) (L : ℝ) :
    ∀ᶠ rs in stages xs, rs.length = xs.length ∧ ∀ r ∈ rs, L ≤ r := by
  induction xs with
  | nil => simp [stages]
  | cons n xs ih =>
    apply (next_stage _).mpr
    filter_upwards [eventually_ge_atTop L] with r hr
    filter_upwards [ih] with rs hs
    exact ⟨congrArg Nat.succ hs.1,List.forall_mem_cons.mpr ⟨hr,hs.2⟩⟩

theorem allowance {ε L : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ * L < ε := by
  have h : Tendsto (fun δ : ℝ ↦ δ * L) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using he.mul_const L
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hp.and (h.eventually (gt_mem_nhds hε))).exists

end BMSZ.Theory.GoodIntegral
