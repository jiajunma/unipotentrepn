import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The Hermitian quotient in Theorem 6.15

We use the complex inner product convention of mathlib, conjugate linear on the left.
No norm topology on the completed smooth tensor product is required. The construction
passes through its actual quotient topology.
-/

noncomputable section

namespace BMSZ.Analysis.Positive
open scoped ComplexConjugate
open Topology

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Both the reality and the sign asserted by Lemma 6.16. -/
def Nonnegative (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

abbrev Form (E : Type*) [AddCommGroup E] [Module ℂ E] := E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ

variable {A : Form E}

/-- Positivity on a dense subspace suffices in the topology of the smooth tensor product. -/
theorem extend [TopologicalSpace E] (hc : Continuous fun z : E × E ↦ A z.1 z.2)
    {D : Set E} (hd : Dense D) (h : ∀ x ∈ D, Nonnegative (A x x)) :
    ∀ x, Nonnegative (A x x) := by
  have ha : Continuous fun x ↦ A x x := hc.comp (continuous_id.prodMk continuous_id)
  have hs : IsClosed {x | Nonnegative (A x x)} :=
    (isClosed_le continuous_const (Complex.continuous_re.comp ha)).inter
      (isClosed_eq (Complex.continuous_im.comp ha) continuous_const)
  exact fun x ↦ closure_minimal (show D ⊆ {y | Nonnegative (A y y)} from fun _ ↦ h _) hs (hd x)

/-- Reality of the diagonal already implies Hermitian symmetry, by polarization. -/
theorem hermitian (h : ∀ x, Nonnegative (A x x)) (x y : E) : conj (A y x) = A x y := by
  have add (u v : E) : (A u v).im + (A v u).im = 0 := by
    have hi := (h (u + v)).2
    simpa only [map_add,LinearMap.add_apply,Complex.add_im,(h u).2,(h v).2,zero_add,
      add_zero,add_comm] using hi
  have hi := add x y
  have hr := add x (Complex.I • y)
  simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im] at hr
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

@[instance_reducible]
def preInner (h : ∀ x, Nonnegative (A x x)) : PreInnerProductSpace.Core ℂ E where
  inner x y := A x y
  conj_inner_symm := hermitian h
  re_inner_nonneg x := (h x).1
  add_left x y z := by rw [map_add,LinearMap.add_apply]
  smul_left x y r := by rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]

/-- Cauchy--Schwarz identifies the null cone with the left kernel of (6.8). -/
theorem null_iff (h : ∀ x, Nonnegative (A x x)) (x : E) :
    (A x x).re = 0 ↔ x ∈ A.ker := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    apply LinearMap.ext
    intro y
    have hp := InnerProductSpace.Core.inner_mul_inner_self_le
      (𝕜 := ℂ) (c := preInner h) x y
    change ‖A x y‖ * ‖A y x‖ ≤ (A x x).re * (A y y).re at hp
    rw [← hermitian h x y, RCLike.norm_conj, hx, zero_mul] at hp
    have hz : A y x = 0 := by
      by_contra hn
      exact (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hn)).not_ge hp
    rw [← hermitian h x y,hz,map_zero,LinearMap.zero_apply]
  · intro hx
    simp [hx]

theorem ker_flip (h : ∀ x, Nonnegative (A x x)) : A.ker ≤ A.flip.ker := by
  intro x hx
  have ha := LinearMap.mem_ker.mp hx
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  rw [LinearMap.flip_apply,← hermitian h y x,ha,LinearMap.zero_apply,map_zero,
    LinearMap.zero_apply]

/-- The positive form on the quotient (6.9) with its inherited topology. -/
def descended (h : ∀ x, Nonnegative (A x x)) : Form (E ⧸ A.ker) :=
  A.liftQ₂ A.ker A.ker le_rfl (ker_flip h)

@[simp] theorem descended_mk (h : ∀ x, Nonnegative (A x x)) (x y : E) :
    descended h (A.ker.mkQ x) (A.ker.mkQ y) = A x y := rfl

/-- Positivity implies that the induced form on the quotient is definite. -/
@[instance_reducible]
def quotientCore (h : ∀ x, Nonnegative (A x x)) : InnerProductSpace.Core ℂ (E ⧸ A.ker) where
  toCore := preInner (A := descended h) (by
    intro z
    obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
    exact h x)
  definite z := by
    obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
    change A x x = 0 → Submodule.Quotient.mk x = 0
    rw [Submodule.Quotient.mk_eq_zero,← null_iff h x]
    exact fun hx ↦ by simp [hx]

theorem descended_pos (h : ∀ x, Nonnegative (A x x)) (z : E ⧸ A.ker) (hz : z ≠ 0) :
    0 < (descended h z z).re := by
  obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
  refine lt_of_le_of_ne (h x).1 ?_
  exact fun he ↦ hz ((Submodule.Quotient.mk_eq_zero A.ker).mpr ((null_iff h x).mp he.symm))

/-- A continuous positive invariant inner product in the original quotient topology. -/
structure UnitaryForm {L : Type*} [TopologicalSpace E] (act : L → E → E) (B : Form E) :
    Prop where
  continuous : Continuous fun z : E × E ↦ B z.1 z.2
  hermitian : ∀ x y, conj (B y x) = B x y
  positive : ∀ x, x ≠ 0 → 0 < (B x x).re
  invariant : ∀ g x y, B (act g x) (act g y) = B x y

/-- Pass to (6.9) for any action intertwining the quotient projection.
The quotient topology is used even if it is finer than the inner product topology. -/
theorem unitary {L : Type*} [TopologicalSpace E] [ContinuousAdd E]
    (h : ∀ x, Nonnegative (A x x)) (hc : Continuous fun z : E × E ↦ A z.1 z.2)
    (act : L → E → E) (actQ : L → (E ⧸ A.ker) → (E ⧸ A.ker))
    (hi : ∀ g x y, A (act g x) (act g y) = A x y)
    (hq : ∀ g x, actQ g (A.ker.mkQ x) = A.ker.mkQ (act g x)) :
    UnitaryForm actQ (descended h) where
  continuous := by
    have hp := A.ker.isOpenQuotientMap_mkQ
    apply (hp.prodMap hp).continuous_comp_iff.mp
    exact hc
  hermitian x y := by
    obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective x
    obtain ⟨y,rfl⟩ := A.ker.mkQ_surjective y
    exact hermitian h x y
  positive := descended_pos h
  invariant g x y := by
    obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective x
    obtain ⟨y,rfl⟩ := A.ker.mkQ_surjective y
    rw [hq,hq]
    exact hi g x y

end BMSZ.Analysis.Positive
