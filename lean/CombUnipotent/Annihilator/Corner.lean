import CombUnipotent.Annihilator.AdMatrix
import CombUnipotent.Annihilator.CentralLayer
import CombUnipotent.Annihilator.MatrixAction

/-!
# Endomorphisms on a translated Verma factor

Only the two finite matrices, the commutator action and the ordinary
Verma endomorphism theorem enter the calculation. The resulting identity
is an identity of matrices modulo the source annihilator.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory BMSZ.Theory.Annihilator TypeAPacket Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {χ : Character R}

namespace Through

variable {D : LieData} {n : Type} [Fintype n] [DecidableEq n]
    {M N : Fibre D.U} {χ : Character D.U} {Δ : D.U →ₐ[ℂ] Matrix n n D.U}
    (t : Through (Arrays.tensor Δ M) N χ)

def compress : Matrix n n D.U →ₗ[ℂ] Module.End ℂ N.V where
  toFun A := t.proj.comp ((Arrays.action M A).comp t.inc)
  map_add' A B := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' c A := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem eval (A : Matrix n n D.U) (x : N.V) :
    t.compress A x = t.proj (Arrays.action M A (t.inc x)) := rfl

theorem ad (r : D.U) (A : Matrix n n D.U) :
    t.compress (Δ r * A - A * Δ r) = N.d r * t.compress A - t.compress A * N.d r := by
  rw [map_sub]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply,t.eval,map_mul,mul_apply_eq_comp,
    show Arrays.action M (Δ r) = (Arrays.tensor Δ M).d r from rfl,t.out,t.inn]

theorem finite (b : D.L → n → n → ℂ) (e : ∀ X i j, Δ (D.gen X) i j =
      (if i = j then D.gen X else 0) + algebraMap ℂ D.U (b X i j))
    (A : Matrix n n D.U) : FiniteAd D N (t.compress A) := by
  obtain ⟨W,hf,ha,hs⟩ := UnderAd.matrices Δ b e A
  refine ⟨W.map t.compress,Module.Finite.iff_fg.mpr (hf.map _),⟨A,ha,rfl⟩,?_⟩
  rintro X _ ⟨B,hb,rfl⟩
  exact ⟨_,hs X B hb,t.ad _ B⟩

/-- The central action on both sides of each matrix is a single
enveloping algebra element on the tensor. -/
theorem corner (A : Matrix n n D.U) (r : D.U) (h : N.d r = t.compress A) :
    Arrays.action M (Δ t.z.val * A * Δ t.z.val) = Arrays.action M (Δ (r*t.z.val)) := by
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun h (t.proj x)
  rw [t.eval,t.formula] at e
  have he := congrArg t.inc e
  rw [t.inn,t.formula,t.formula] at he
  rw [map_mul,map_mul,map_mul Δ,map_mul]
  exact he.symm

end Through

/-- The corner identity is required for all matrices, independently of
the choice of finite-dimensional representation of the compact group. -/
structure Corner {n : Type} [Fintype n] [DecidableEq n]
    (Δ : R →ₐ[ℂ] Matrix n n R) (M : Fibre R) (χ : Character R) where
  z : Subalgebra.center ℂ R
  one : χ z = 1
  lift (A : Matrix n n R) : ∃ u : R,
    Arrays.action M (Δ z.val * A * Δ z.val) = Arrays.action M (Δ u)

theorem Corner.transfer {n : Type} [Fintype n] [DecidableEq n]
    {Δ : R →ₐ[ℂ] Matrix n n R} (t : Corner Δ M χ) (h : M.ann ≤ N.ann) :
    Nonempty (Corner Δ N χ) := by
  refine ⟨t.z,t.one,fun A ↦ ?_⟩
  obtain ⟨u,hu⟩ := t.lift A
  exact ⟨u,Arrays.transfer h hu⟩

end BMSZ.Counting.Continuation.AV
