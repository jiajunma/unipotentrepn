import CombUnipotent.Theory.JAMSMassGrowth
import CombUnipotent.Theory.JAMSBlockIntegral

/-! # The initial moment and its continuous majorant -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_initial_order {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {X : Action G} {n : ℕ} {m : G → Mat n} {d
    : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW m X d) {B : Positive.Form X.V} (hc :
    Continuous fun z : X.V × X.V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x)) :
    ∃ k : ℕ, ∀ w : G → ℝ, Continuous w → Integrable (fun g ↦ w g ^ 2 *
      (BMSZ.Theory.Paper.JAMS.height m) g ^ (2*k)) μ → ∃ A : X.V → ℝ, Continuous A ∧ ∀ v : X.V,
      MassFinite μ w B (fun g ↦ X.act g v) ∧ massTotal μ w B (fun g ↦ X.act g v) ≤ A v := by
  obtain ⟨p, hr⟩ := mass_form_seminorm hb
  obtain ⟨hpc, he⟩ := mass_form_root hb hc p hr
  obtain ⟨k, q, hq, hm⟩ := mass_growth_square _ _ (mass_growth_on_action ht) p hpc he
  refine ⟨k, ?_⟩
  intro w hw hi
  refine ⟨_, mass_continuous_majorant μ w (BMSZ.Theory.Paper.JAMS.height m) k q hq, ?_⟩
  intro v
  exact mass_growth_integral μ hw hc hb (ht.2.2.2.1 v) (BMSZ.Theory.Paper.JAMS.height m) k (q v) hi (fun g ↦ hm g v)

theorem mass_uniform_majorant  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (w : G → ℝ) {X : Action G} {p q n : ℕ} {E
    : Fin n → Fin n → Module.End ℂ X.V} {a : Fin p → Fin n} {b : Fin q → Fin n} {B : Positive.Form
    X.V} (A : X.V → ℝ) (hA : ∀ v : X.V, MassFinite μ w B (fun g ↦ X.act g v) ∧ massTotal μ w B (fun
    g ↦ X.act g v) ≤ A v) (ht : ∃ d : ℕ, ∀ v : X.V, MassFinite μ w B (fun g ↦ X.act g v) → ∀ k,
    MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) (fun g ↦ X.act g v) ∧ massTotal μ w
    (ladderForm (fun i j ↦ E (b j) (a i)) B k) (fun g ↦ X.act g v) ≤ ((k:ℝ)+1)^d * massTotal μ w B
    (fun g ↦ X.act g v)) :
    ∃ d : ℕ, ∀ (k : ℕ) (v : X.V), MassFinite μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) (fun
      g ↦ X.act g v) ∧ massTotal μ w (ladderForm (fun i j ↦ E (b j) (a i)) B k) (fun g ↦ X.act g
      v) ≤ ((k:ℝ)+1)^d * A v := by
  obtain ⟨d, h⟩ := ht
  refine ⟨d, ?_⟩
  intro k v
  have hh := h v (hA v).1
  exact ⟨(hh k).1, (hh k).2.trans (mul_le_mul_of_nonneg_left (hA v).2 (by positivity))⟩

end BMSZ.Theory.Paper.JAMS
