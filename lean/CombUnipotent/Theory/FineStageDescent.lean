import CombUnipotent.Theory.FineStageCompose

/-! # Normalized vector-valued extension by two parabolic factors -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open InducedUnitary MeasureTheory
open FineSections (toParabolic)
variable {G M : Type} [Group G] [Group M]
    [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    (A : Decomposition Q dk) (X : Action M) (b : Q →* M) (a : Q →* ℂ)

/-- The outer transition in the given inducing coordinates. -/
def step (q : Q) (x : X.V) := (Real.sqrt (A.δ q) : ℂ) • a q • X.act (b q) x

theorem step_one (x : X.V) : step A X b a 1 x = x := by
  simp [step]

theorem step_mul (q p : Q) (x : X.V) :
    step A X b a (q*p) x = step A X b a q (step A X b a p x) := by
  rw [step,step,step,map_mul,map_mul,map_mul,map_mul,Real.sqrt_mul (A.positive q).le,
    Complex.ofReal_mul,map_smul,map_smul,mul_smul,mul_smul,smul_comm (Real.sqrt (A.δ p) : ℂ) (a q)]
  rfl

/-- Extend a compact vector without choosing a smooth system of
representatives for the compact quotient. -/
def extend (v : K → X.V) (g : G) : X.V := step A X b a (A.q g) (v (A.κ g))

variable {v : K → X.V}
    (h : ∀ u : Q.comap K.subtype, ∀ k,
      v (u.val*k) = step A X b a (toParabolic Q K u) (v k))
include h

theorem extend_apply (q : Q) (k : K) : extend A X b a v (q*k) = step A X b a q (v k) := by
  let p := A.q (q*k)
  let l := A.κ (q*k)
  have he : (↑p : G) * (↑l : G) = (↑q : G) * (↑k : G) := A.factor _
  have hr : (↑(k*l⁻¹ : K) : G) = (↑(q⁻¹*p : Q) : G) := by
    change (↑k : G) * (↑l : G)⁻¹ = (↑q : G)⁻¹ * p
    rw [← inv_mul_cancel_left (↑q : G) k.val,← he,mul_assoc,mul_inv_cancel_right]
  let u : Q.comap K.subtype := ⟨k*l⁻¹,by
    change (↑(k*l⁻¹ : K) : G) ∈ Q
    rw [hr]
    exact Subtype.prop _⟩
  have hu : toParabolic Q K u = q⁻¹*p := Subtype.ext hr
  have hv := h u l
  rw [hu,show u.val * l = k from inv_mul_cancel_right _ _] at hv
  change step A X b a p (v l) = _
  rw [hv,← step_mul,mul_inv_cancel_left]

theorem extend_compact (k : K) : extend A X b a v k = v k := by
  simpa [step_one] using extend_apply A X b a h 1 k

theorem extend_covariant (q : Q) (x : G) :
    extend A X b a v (q*x) = step A X b a q (extend A X b a v x) := by
  obtain ⟨p,k,rfl⟩ : ∃ p : Q, ∃ k : K, x = p*k := ⟨_,_,(A.factor x).symm⟩
  rw [← mul_assoc,← Subgroup.coe_mul,extend_apply A X b a h,extend_apply A X b a h,step_mul]

end BMSZ.Theory.FineStage
