import CombUnipotent.Theory.GoodIntegralTowerCutoff

/-! # Independent radii at all residual Haar integrations -/

noncomputable section

namespace BMSZ.Theory.MixedIntegral
open Filter Topology
open scoped Classical

/-- A separate real radius at each stage, all bounded below by the same R. -/
def larger (n : ℕ) (R : ℝ) : Set (List ℝ) :=
  {rs | rs.length = n ∧ ∀ r ∈ rs, R ≤ r}

def radii (n : ℕ) : Filter (List ℝ) := ⨅ R : ℝ, 𝓟 (larger n R)

theorem radii_basis (n : ℕ) : (radii n).HasBasis (fun _ ↦ True) (larger n) := by
  apply hasBasis_iInf_principal
  intro R S
  exact ⟨max R S,fun _ h ↦ ⟨h.1,fun r hr ↦ (le_max_left _ _).trans (h.2 r hr)⟩,
    fun _ h ↦ ⟨h.1,fun r hr ↦ (le_max_right _ _).trans (h.2 r hr)⟩⟩

instance (n : ℕ) : (radii n).NeBot := by
  apply (radii_basis n).neBot_iff.mpr
  intro R _
  refine ⟨List.replicate n R,List.length_replicate,?_⟩
  intro r hr
  exact le_of_eq (List.mem_replicate.mp hr).2.symm

theorem eventually_radii {n : ℕ} {P : List ℝ → Prop} :
    (∀ᶠ rs in radii n, P rs) ↔ ∃ R : ℝ, 0 ≤ R ∧
      ∀ rs : List ℝ, rs.length = n → (∀ r ∈ rs, R ≤ r) → P rs := by
  rw [(radii_basis n).eventually_iff]
  constructor
  · rintro ⟨R,_,h⟩
    exact ⟨max 0 R,le_max_left _ _,fun _ hn hs ↦
      h ⟨hn,fun r hr ↦ (le_max_right _ _).trans (hs r hr)⟩⟩
  rintro ⟨R,_,h⟩
  exact ⟨R,trivial,fun _ hx ↦ h _ hx.1 hx.2⟩

open GoodIntegral GoodIntegral.TowerBounds Analysis.SectionTen.InductionStep

theorem at_radii {M : LiftPlan} {xs : DualPart} {p : Paint xs} {x y : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ} (h : Process M p x y F) (g : (M.obj p).G) :
    Tendsto (fun rs ↦ F rs g) (radii xs.length) (𝓝 (coefficient (chain M p) g x y)) := by
  rw [_root_.Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR,hc⟩ := cutoff h hε
  refine eventually_radii.mpr ⟨R,hR,fun rs hn hs ↦ ?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hc rs hn hs g

end BMSZ.Theory.MixedIntegral
