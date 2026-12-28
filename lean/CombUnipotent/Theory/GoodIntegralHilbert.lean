import CombUnipotent.Theory.GoodIntegralFixed

/-! # The actual Hilbert action in the real-group coordinates of the chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Orbit
open scoped InnerProductSpace
variable {S : Stage} {X : Smooth S} {G : Type} [Group G] {Y : Action G} {e : Fin 2}

namespace Transport
variable (D : Transport X e Y) (w : Witness X)

abbrev embed : Y.V →ₗ[ℂ] w.form.space.H :=
  w.form.space.embed.comp D.i.symm.toLinearMap

theorem inner (x y : Y.V) : ⟪D.embed w x,D.embed w y⟫_ℂ = (D.form w).B y x :=
  w.form.space.pair (D.i.symm x) (D.i.symm y)

theorem embed_continuous : Continuous (D.embed w) :=
  (w.form.space.continuous w.form).comp D.i.symm.continuous

theorem embed_injective : Function.Injective (D.embed w) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  have h := D.positive w x Submodule.mem_top hn
  rw [one_mul,Hermitian.val,← D.inner,hx,inner_zero_left] at h
  exact lt_irrefl (0 : ℝ) h

theorem embed_dense : DenseRange (D.embed w) :=
  w.form.space.dense.comp D.i.symm.surjective.denseRange (w.form.space.continuous w.form)

theorem strong (x : Y.V) : Continuous (fun h ↦ Y.act (D.group h) x) := by
  obtain ⟨x,rfl⟩ := D.i.surjective x
  simp_rw [D.action]
  exact ((FinalTwist.continuous_det S).pow e.val).smul (D.i.continuous.comp (X.strong x))

def operators : S.G →* (Y.V →L[ℂ] Y.V) where
  toFun g := ⟨Y.act (D.group g),Y.cont _⟩
  map_one' := by
    ext x
    change Y.act (D.group 1) x = x
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    ext x
    change Y.act (D.group (g*h)) x = Y.act (D.group g) (Y.act (D.group h) x)
    rw [map_mul,map_mul]
    rfl

def bridge : Bridge S.G Y.V w.form.space.H where
  embed := D.embed w
  dense := D.embed_dense w
  op := UnitaryForm.equivalence D.operators
  one x := by change Y.act (D.group 1) x = x; rw [map_one,map_one]; rfl
  mul g h x := by
    change Y.act (D.group (g*h)) x = Y.act (D.group g) (Y.act (D.group h) x)
    rw [map_mul,map_mul]
    rfl
  norm g x := by
    change ‖D.embed w (Y.act (D.group g) x)‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ),D.inner,D.inner,D.invariant]
  cont x := (D.embed_continuous w).comp (D.strong x)

theorem act (g : S.G) (x : Y.V) :
    (D.bridge w).act g (D.embed w x) = D.embed w (Y.act (D.group g) x) :=
  (D.bridge w).act_eq g x

theorem completion (g : S.G) (x y : Y.V) :
    Positive.coeff (D.bridge w).act (D.embed w x) (D.embed w y) g =
      (D.form w).B (Y.act (D.group g) y) x :=
  ((D.bridge w).coefficient x y g).trans (D.inner w x (Y.act (D.group g) y))

end Transport

end BMSZ.Theory.GoodIntegral
