import CombUnipotent.Analysis.OpenCellCompactEstimate

/-! # Iteration of the compact derivative estimate -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E Q : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {τ : ℂ →+* ℂ} {j : E →SL[τ] C(K,Q)}
  {P : Set (ℝ → K)}

abbrev Axis (P : Set (ℝ → K)) := {p : ℝ → K // p ∈ P ∧ Direction p}

def segment (p : Axis P) : Module.End ℝ C(K,ℝ) where
  toFun f := ⟨fun k ↦ ∫ t in (0:ℝ)..1, f (k*p.val t),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun k t ↦ f (k*p.val t))
      (f.continuous.comp (continuous_fst.mul (p.property.2.cont.comp continuous_snd))) _ _⟩
  map_add' f g := by
    ext k
    exact intervalIntegral.integral_add
      ((f.continuous.comp (continuous_const.mul p.property.2.cont)).intervalIntegrable _ _)
      ((g.continuous.comp (continuous_const.mul p.property.2.cont)).intervalIntegrable _ _)
  map_smul' c f := by
    ext k
    exact intervalIntegral.integral_smul c (fun t ↦ f (k*p.val t))

omit [CompactSpace K] in
theorem segment_mono (p : Axis P) : Monotone (segment p) := by
  intro f g h
  apply ContinuousMap.le_def.mpr
  intro k
  exact intervalIntegral.integral_mono_on zero_le_one
    ((f.continuous.comp (continuous_const.mul p.property.2.cont)).intervalIntegrable _ _)
    ((g.continuous.comp (continuous_const.mul p.property.2.cont)).intervalIntegrable _ _)
    (fun t _ ↦ h _)

def box : List (Axis P) → Module.End ℝ C(K,ℝ)
  | [] => LinearMap.id
  | p::ps => (segment p).comp (box ps)

def mass (j : E →SL[τ] C(K,Q)) (u : E) : C(K,ℝ) :=
  ⟨fun k ↦ ‖j u k‖ ^ 2, (j u).continuous.norm.pow 2⟩

omit [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  [PolynormableSpace ℂ E] [CompactSpace K] in
theorem mass_le {p : Axis P} {T : E →L[ℂ] E}
    (hp : Weak (σ ∘ p.val))
    (hd : ∀ x, Tendsto (delta (fun t ↦ σ (p.val t) x)) atTop (𝓝 (T x)))
    (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (he : ∀ k x y, j (σ k y) x = j y (x*k)) (u : E) :
    mass j u ≤ segment p ((2:ℝ) • mass j u + mass j (T u)) :=
  fun x ↦ line p.property.2 hp hd hτ he u x

omit [CompactSpace K] in
theorem iterate_box
    (hσ : WeakOn σ P)
    (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (he : ∀ k x y, j (σ k y) x = j y (x*k))
    (ps : List (Axis P)) :
    ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E), (∀ i, Word σ P (T i)) ∧
      ∀ (L : C(K,ℝ) →ₗ[ℝ] ℝ), Monotone L → ∀ u r,
        (∀ i, L (box ps (mass j (T i u))) ≤ r) →
          L (mass j u) ≤ 3^ps.length * r := by
  induction ps with
  | nil =>
    refine ⟨1,fun _ ↦ .id ℂ E,fun _ ↦ .identity,fun L _ u r h ↦ ?_⟩
    simpa [box] using h 0
  | cons p ps ih =>
    obtain ⟨n,T,ht,h⟩ := ih
    have h' := hσ _ p.property.1
    obtain ⟨B,hb⟩ := h'.derivative
    let R (l : Fin n) := (T l).comp B
    refine ⟨n+n,Fin.append T R,?_,fun L hL u r hu ↦ ?_⟩
    · intro i
      refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
      · rw [Fin.append_left]; exact ht k
      · rw [Fin.append_right]; exact (ht k).comp (.derivative p.property.1 hb)
    let M : C(K,ℝ) →ₗ[ℝ] ℝ := L.comp (segment p)
    have hm : Monotone M := hL.comp (segment_mono p)
    have h₁ := h M hm u r fun i ↦ by
      simpa only [box,Fin.append_left] using! hu (Fin.castAdd n i)
    have h₂ := h M hm (B u) r fun i ↦ by
      simpa only [box,Fin.append_right] using! hu (Fin.natAdd n i)
    apply (hL (mass_le (p := p) h' hb hτ he u)).trans
    change M ((2:ℝ) • mass j u + mass j (B u)) ≤ _
    rw [map_add,map_smul,smul_eq_mul,List.length_cons,pow_succ]
    linarith

end Compact
end BMSZ.Analysis.OpenCell
