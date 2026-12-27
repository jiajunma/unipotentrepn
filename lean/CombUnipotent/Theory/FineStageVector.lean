import CombUnipotent.Theory.FineStageSmooth

/-! # From the scalar picture of the complete flag to the vector picture of the outer induction -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

variable {K H W L N : Type} [Group K] [Group H] [Group W] [Group L] [Group N]
    {r : H →* K} {p : H →* W} {j : L →* W} {s : N →* H} {t : N →* L}
    {a : H →* ℂ} {β : L →* ℂ}
variable [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
    [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace W] [T2Space W]
    {M : Type} [Group M] {i : W →* M} {X : Action M}

namespace Square
variable (d : Square p j s t) (P : Picture i j β X)
    (hr : Continuous r) (hp : Continuous p) (ha : Continuous a)
    {f : K → ℂ} (hc : Continuous f) (hf : RightFinite f) (h : Law r s t a β f)

/-- Evaluate inner sections after pulling back along the compact
block quotient and twisting by the outer character. -/
def read (P : Picture i j β X) (p : H →* W) (a : H →* ℂ) : X.V →ₗ[ℂ] (H → ℂ) where
  toFun v u := a u * P.eval (p u) v
  map_add' _ _ := by funext u; rw [map_add,mul_add]; rfl
  map_smul' _ _ := by funext u; rw [map_smul]; exact mul_left_comm _ _ _

omit [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H] [T2Space W] in
theorem read_injective (a : H →* ℂ) (ho : Function.Surjective p) :
    Function.Injective (read P p a) := by
  intro v w e
  apply P.separates
  intro x
  obtain ⟨u,rfl⟩ := ho x
  exact mul_left_cancel₀ (show a u ≠ 0 from (a.toHomUnits u).ne_zero) (congrFun e u)

include d hr hp ha hc hf h

theorem inner (k : K) : ∃ v, read P p a v = fun u ↦ f (r u * k) := by
  obtain ⟨v,hv⟩ := P.extend (fibre r p a f k) (d.fibre_continuous h hr hp ha hc k)
    (d.fibre_finite h hf k) (d.fibre_covariant h k)
  refine ⟨v,?_⟩
  funext u
  change a u * P.eval (p u) v = _
  rw [hv,d.fibre_apply h,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

variable [CompactSpace K]

/-- The recovered vectors depend smoothly on the outer compact
variable. Only a linear inverse on a finite-dimensional space of
translates is used for this regularity. -/
theorem realize {E : Set (ℝ → K)} (he : ∀ d ∈ E, Direction d) :
    ∃ v : K → X.V, SmoothInduction.Smooth E v ∧
      (∀ u k, v (r u*k) = a u • X.act (i (p u)) (v k)) ∧
      ∀ k, P.eval 1 (v k) = f k := by
  let A := read P p a
  obtain ⟨L,hL⟩ := A.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (read_injective P a d.onto))
  let R : (K → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.funLeft ℂ ℂ r
  let v (k : K) := (L.comp R) (fun x ↦ f (x*k))
  have hv (u : H) (k : K) : a u * P.eval (p u) (v k) = f (r u*k) := by
    obtain ⟨x,hx⟩ := d.inner P hr hp ha hc hf h k
    have h₁ : v k = x := by
      change L (fun u ↦ f (r u*k)) = x
      rw [← hx]
      exact DFunLike.congr_fun hL x
    rw [h₁]
    exact congrFun hx u
  refine ⟨v,smooth (L.comp R) hc hf he,?_,?_⟩
  · intro u k
    apply P.separates
    intro x
    obtain ⟨w,rfl⟩ := d.onto x
    apply mul_left_cancel₀ (show a w ≠ 0 from (a.toHomUnits w).ne_zero)
    rw [hv,map_smul,smul_eq_mul,P.translate,← map_mul,← mul_assoc (a w),← map_mul a,
      hv,map_mul,mul_assoc]
  · intro k
    simpa using hv 1 k

end Square

end BMSZ.Theory.FineStage
