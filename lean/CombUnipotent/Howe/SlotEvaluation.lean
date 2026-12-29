import CombUnipotent.Howe.SlotInduction
import CombUnipotent.Howe.Bidegree
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Coordinates on one phase and homogeneous polynomial functions

For an injective chart onto the second phase, substitution into its
inverse followed by evaluation identifies a homogeneous polynomial
slot with the corresponding space of scalar functions.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis.SectionTen.Moment.Fock Module MvPolynomial

variable {E ι : Type} [AddCommGroup E] [Module ℂ E] {P : Split E}
  {β : (ι → ℂ) →ₗ[ℂ] E}

structure Coordinates (P : Split E) (β : (ι → ℂ) →ₗ[ℂ] E) where
  read : E →ₗ[ℂ] (ι → ℂ)
  inverse : ∀ z, read (β z) = z
  project : ∀ x, β (read x) = P.neg x

namespace Coordinates

theorem of_range (hi : Function.Injective β)
    (hr : ∀ x, x ∈ LinearMap.range β ↔ P.neg x = x) : Nonempty (Coordinates P β) := by
  obtain ⟨l, hl⟩ := β.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h (z) : l (β z) = z := DFunLike.congr_fun hl z
  refine ⟨l.comp P.neg, fun z ↦ ?_, fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply, (hr _).mp (LinearMap.mem_range_self β z), h]
  obtain ⟨z, hz⟩ := (hr (P.neg x)).mpr (P.neg_neg x)
  rw [LinearMap.comp_apply, ← hz, h]

variable (c : Coordinates P β)

def evaluate : Pol ι →ₗ[ℂ] (E → ℂ) where
  toFun p := fun x ↦ eval (c.read x) p
  map_add' := fun p q ↦ funext fun x ↦ map_add (eval (c.read x)) p q
  map_smul' := fun a p ↦ funext fun x ↦ by
    change eval (c.read x) (a • p) = a * eval (c.read x) p
    rw [← C_mul', map_mul, eval_C]

theorem at_chart (p : Pol ι) (z : ι → ℂ) : c.evaluate p (β z) = eval z p := by
  change eval (c.read (β z)) p = _
  rw [c.inverse]

theorem injective : Function.Injective c.evaluate := by
  intro p q h
  apply MvPolynomial.funext
  intro z
  rw [← c.at_chart p z, ← c.at_chart q z, h]

theorem evaluate_mul (p q : Pol ι) : c.evaluate (p*q) = c.evaluate p * c.evaluate q :=
  funext fun x ↦ map_mul (eval (c.read x)) p q

theorem evaluate_X (i : ι) : c.evaluate (X i) ∈ side P.neg 1 := by
  have he : c.evaluate (X i) = fun x ↦ c.read (P.neg x) i := by
    funext x
    change eval (c.read x) (X i) = _
    rw [eval_X, ← c.project, c.inverse]
  rw [he]
  exact side_one P.neg ((LinearMap.proj i).comp c.read)

variable [Fintype ι]

theorem slot_le (d : ℕ) : Slot ι d ≤ (side P.neg d).comap c.evaluate := by
  refine slot_induction (fun n ↦ (side P.neg n).comap c.evaluate) ?_ ?_ d
  · show c.evaluate 1 ∈ side P.neg 0
    rw [show c.evaluate 1 = 1 from funext fun x ↦ map_one (eval (c.read x)), side, pow_zero]
    exact Submodule.one_le.mp le_rfl
  intro n p hp i
  show c.evaluate (p * X i) ∈ side P.neg (n+1)
  rw [c.evaluate_mul, ← side_mul]
  exact Submodule.mul_mem_mul hp (c.evaluate_X i)

theorem linear_form (L : Dual ℂ E) : ∃ r : Pol ι, IsHomogeneous r 1 ∧
    ∀ x, eval (c.read x) r = L (P.neg x) := by
  let e := Pi.basisFun ℂ ι
  refine ⟨∑ i, L (β (e i)) • X i, IsHomogeneous.sum _ _ _ ?_, fun x ↦ ?_⟩
  · intro i _
    rw [← C_mul']
    exact (isHomogeneous_X ℂ i).C_mul _
  rw [map_sum, ← c.project]
  conv_rhs => rw [← e.sum_repr (c.read x)]
  simp only [e, Pi.basisFun_repr, ← C_mul', map_mul, eval_C, eval_X, map_sum,
    map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem slot_range (d : ℕ) : (Slot ι d).map c.evaluate = side P.neg d := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (c.slot_le d))
    (le_trans (side_span _ _).le (Submodule.span_le.mpr ?_))
  rintro _ ⟨L, rfl⟩
  obtain ⟨r, hr, he⟩ := c.linear_form L
  refine ⟨r ^ d, (mem_homogeneousSubmodule _ _).mpr (by simpa using hr.pow d), ?_⟩
  funext x
  change eval (c.read x) (r ^ d) = _
  rw [map_pow, he]

def slotEquiv (d : ℕ) : Slot ι d ≃ₗ[ℂ] side P.neg d :=
  LinearEquiv.ofBijective
    ((c.evaluate.comp (Slot ι d).subtype).codRestrict _ fun p ↦ c.slot_le d p.prop)
    ⟨fun _ _ h ↦ Subtype.ext (c.injective (congrArg Subtype.val h)), fun f ↦ by
      obtain ⟨p, hp, he⟩ := (show f.val ∈ (Slot ι d).map c.evaluate from
        (c.slot_range d).symm ▸ f.prop)
      exact ⟨⟨p, hp⟩, Subtype.ext he⟩⟩

theorem slotEquiv_apply (d : ℕ) (p : Slot ι d) : (c.slotEquiv d p).val = c.evaluate p.val := rfl

end Coordinates
end BMSZ.Howe
