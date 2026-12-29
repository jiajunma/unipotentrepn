import CombUnipotent.Howe.ScaleFunctional

/-!
# Equivalence of the limit seminorms

The argument applies to any normalized family with the scaled first
derivative bound, independently of failure of polynomial comparison.
In particular all translates have exactly the same null space.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Filter Topology Analysis.OpenCell.Frechet
open scoped SchwartzMap

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {n : ℕ}
  {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [SeparatingDual ℂ E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x) (q : Controlled π)
  {r : ℕ → ℝ} {v : ℕ → E}

def Window.testMap (a : Window c) (t : ℝ) (x : E) : 𝓢(Box n, ℂ) →ₗ[ℂ] E where
  toFun φ := a.smear hs t φ x
  map_add' φ ψ := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [map_add]
    exact map_add (windowCoefficient hs a t x L) φ ψ
  map_smul' z φ := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    rw [map_smul]
    exact map_smul (windowCoefficient hs a t x L) z φ

variable {hs q}
  {l : G → 𝓢(Box n, ℂ) → ℝ}
  (hl : ∀ g φ, Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))) along
    (𝓝 (l g φ)))

def translated_seminorm (g : G) : Seminorm ℂ 𝓢(Box n, ℂ) := by
  let p (i : ℕ) := q.p.comp ((π g⁻¹).toLinearMap.comp ((Window.unit c).testMap hs (r i) (v i)))
  have h (φ) : Tendsto (fun i ↦ p i φ) along (𝓝 (l g φ)) := hl g φ
  exact Seminorm.of (l g) (fun φ ψ ↦ le_of_tendsto_of_tendsto' (h (φ+ψ)) ((h φ).add (h ψ))
    (fun i ↦ map_add_le_add (p i) φ ψ)) (fun z φ ↦ tendsto_nhds_unique (h (z • φ))
      (((h φ).const_mul ‖z‖).congr fun i ↦ (map_smul_eq_mul (p i) z φ).symm))

include hl in
omit [SeparatingDual ℂ E] in
theorem translated_le (g h : G) (φ : 𝓢(Box n, ℂ)) :
    l g φ ≤ q.cost (g⁻¹*h) * l h φ := by
  refine le_of_tendsto_of_tendsto' (hl g φ) ((hl h φ).const_mul _) fun i ↦ ?_
  have b := q.bound (g⁻¹*h) (π h⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_right] at b
  exact b

variable (c hs q)
theorem equivalent_limits (hd : ∀ j, Generates π (c.d j) (D j))
    (hr : Tendsto r along (𝓝[>] 0)) (hn : ∀ i, 0 < r i)
    (hv : ∀ i, q.p (v i) = 1) (hb : ∀ i j, q.p (D j (v i)) ≤ (r i)⁻¹) :
    ∃ p : G → Seminorm ℂ 𝓢(Box n, ℂ),
      (∀ g φ, Tendsto (fun i ↦ q.p (π g⁻¹ ((Window.unit c).smear hs (r i) φ (v i)))) along
        (𝓝 (p g φ))) ∧ (∀ g, Continuous (p g)) ∧
      (∃ φ, ∀ g, 0 < p g φ) ∧ (∀ g h φ, p g φ ≤ q.cost (g⁻¹*h) * p h φ) := by
  obtain ⟨l,hl⟩ := translated_limit c hs q r hv
  let p := translated_seminorm hl
  refine ⟨p, hl,fun g ↦ ?_,?_,translated_le hl⟩
  · obtain ⟨u,hu,h⟩ := limit_bound hv hl g
    exact Seminorm.continuous_of_le hu (show p g ≤ u from h)
  choose L hL hlv using fun i ↦ norming q.cont (v i)
  obtain ⟨M,hM⟩ := scalar_limit c hs q r hv L hL
  obtain ⟨φ,hφ⟩ := limit_nonzero hd hr hn hb hL (fun i ↦ (hlv i).trans (hv i)) hM
  refine ⟨φ,fun g ↦ ?_⟩
  exact pos_of_mul_pos_right ((norm_pos_iff.mpr hφ).trans_le (dominated hL hM hl g φ))
    (q.pos g).le

end BMSZ.Howe.Scale
