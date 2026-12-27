import CombUnipotent.Analysis.CartanJacobianFold

/-!
# The invariant differential from a matrix representation

A representation of the group in a normed algebra only needs to be
faithful on the chosen Lie algebra frame. It can have a finite kernel.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Matrix Set RootDensity Real

variable {G E B : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [NormedRing B] [NormedAlgebra ℝ B]

/-- Covariance of the first derivative, deduced from left translation in
the ambient algebra. Uniqueness of the derivative is local to each overlap. -/
theorem Chart.derivative_covariance (P : Chart G E) (ρ : G →* B)
    (hs : ∀ x ∈ P.D, DifferentiableAt ℝ (ρ ∘ P.F) x) (g : G) (x : E)
    (hx : x ∈ overlap P.F P.D g)
    (hu : UniqueDiffWithinAt ℝ (overlap P.F P.D g) x) (v : E) :
    fderiv ℝ (ρ ∘ P.F) (change P.F P.B g x) (P.deriv g x v) =
      ρ g * fderiv ℝ (ρ ∘ P.F) x v := by
  have hl := (hs _ (P.transport hx).1.1).hasFDerivAt.comp_hasFDerivWithinAt x (P.smooth g x hx)
  have hr := ((hs x hx.1).hasFDerivAt.const_mul (ρ g)).hasFDerivWithinAt
    (s := overlap P.F P.D g)
  have h : EqOn ((ρ ∘ P.F) ∘ change P.F P.B g)
      (fun z ↦ ρ g * (ρ ∘ P.F) z) (overlap P.F P.D g) := by
    intro y hy
    simp only [Function.comp_apply,(P.transport hy).2.1,map_mul]
  exact DFunLike.congr_fun (hu.eq hl (hr.congr h (h hx))) v

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the logarithmic derivative is expressed in a fixed basis, it
transforms by the ordinary matrix of the transition derivative. -/
theorem Chart.coframe (P : Chart G E) (ρ : G →* B)
    (b : Module.Basis ι ℝ E) (Φ : (ι → ℝ) → B) (hi : Function.Injective Φ)
    (L : E → Matrix ι ι ℝ)
    (hs : ∀ x ∈ P.D, DifferentiableAt ℝ (ρ ∘ P.F) x)
    (hm : ∀ x ∈ P.D, ∀ v, fderiv ℝ (ρ ∘ P.F) x v = ρ (P.F x) * Φ (L x *ᵥ b.equivFun v))
    (g : G) (x : E) (hx : x ∈ overlap P.F P.D g)
    (hu : UniqueDiffWithinAt ℝ (overlap P.F P.D g) x) :
    L (change P.F P.B g x) * LinearMap.toMatrix b b (P.deriv g x).toLinearMap = L x := by
  apply Matrix.mulVec_injective
  funext w
  obtain ⟨v,rfl⟩ := b.equivFun.surjective w
  have h := P.derivative_covariance ρ hs g x hx hu v
  rw [hm _ (P.transport hx).1.1,hm x hx.1,← mul_assoc (ρ g),← map_mul,
    (P.transport hx).2.1] at h
  have h' := congrArg (ρ (g * P.F x)⁻¹ * ·) h
  rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,
    ← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at h'
  rw [← Matrix.mulVec_mulVec, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]
  exact hi h'

variable (R : Signature) (m : ℕ)

/-- Left compact tangent after conjugation by the inverse Cartan element.
The parameter z records the centralizer part of a local section. -/
def leftColumn (t : Coord R.rank) (v : Axes R m → ℝ) (z : Fin m → ℝ) :
    Axes R m → ℝ
  | .inl (.inl (.inl a)) => exp (R.rootVal t a) / 2 * v (.inl (.inl (.inl a)))
  | .inl (.inl (.inr a)) => exp (-R.rootVal t a) / 2 * v (.inl (.inl (.inl a)))
  | .inl (.inr j) => z j
  | .inr _ => 0

/-- The second compact tangent uses a right logarithmic derivative. -/
def rightColumn (v : Axes R m → ℝ) (z : Fin m → ℝ) : Axes R m → ℝ
  | .inl (.inl (.inl a)) => v (.inl (.inl (.inr a)))
  | .inl (.inl (.inr a)) => v (.inl (.inl (.inr a)))
  | .inl (.inr j) => v (.inl (.inr j)) - z j
  | .inr _ => 0

def radialColumn (v : Axes R m → ℝ) : Axes R m → ℝ
  | .inl _ => 0
  | .inr i => v (.inr i)

theorem columns (t : Coord R.rank) (v : Axes R m → ℝ) (z : Fin m → ℝ) :
    leftColumn R m t v z + radialColumn R m v + rightColumn R m v z =
      block R m t *ᵥ v := by
  funext j
  rcases j with (((a|a)|a)|a) <;>
    simp [leftColumn,rightColumn,radialColumn,block,weights,fromBlocks_mulVec,
      Matrix.mulVec_diagonal]

end BMSZ.Analysis.Polar
