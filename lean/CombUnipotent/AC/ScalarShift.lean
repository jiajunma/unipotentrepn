import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.Annihilator.CyclicEquivalence

/-! # A scalar shift obstructed on a countable union of finite spaces -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℂ E] {v : E} {T : End ℂ E}

theorem no_eigenvalue (hi : ∀ a : ℂ, Function.Injective (fun x ↦ T x - a • x))
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hs : ∀ x ∈ W, T x ∈ W) :
    W = ⊥ := by
  by_contra h
  have := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (T.restrict hs)
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  apply hx.2
  apply Subtype.ext
  apply hi a
  change T x.val - a • x.val = T 0 - a • (0 : E)
  have he : T x.val = a • x.val := congrArg Subtype.val hx.apply_eq_smul
  rw [he,sub_self,map_zero,smul_zero,sub_zero]

/-- Only finitely many inverse images of a fixed nonzero vector
under the scalar shifts can belong to a given finite space. -/
theorem finite_shifts (hi : ∀ a : ℂ, Function.Injective (fun x ↦ T x - a • x))
    (hv : v ≠ 0) (f : ℂ → E) (hf : ∀ a, T (f a) - a • f a = v)
    (B : Submodule ℂ E) [FiniteDimensional ℂ B] : {a | f a ∈ B}.Finite := by
  let S := {a | f a ∈ B}
  let W := Submodule.span ℂ (f '' S)
  have hle : W ≤ B := Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact ha)
  have := Submodule.finiteDimensional_of_le hle
  have hw (a) (ha : a ∈ S) : f a ∈ W :=
    Submodule.subset_span (Set.mem_image_of_mem f ha)
  have he (a) : T (f a) = v + a • f a := sub_eq_iff_eq_add.mp (hf a)
  have h : v ∉ W := by
    intro hm
    have ht : W ≤ W.comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      change T (f a) ∈ W
      rw [he]
      exact W.add_mem hm (W.smul_mem a (hw _ ha))
    exact hv ((Submodule.mem_bot ℂ).mp ((no_eigenvalue hi W (fun _ hx ↦ ht hx)).le hm))
  obtain ⟨l,hl,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  let p : End ℂ E := LinearMap.id - ((l v)⁻¹ • l).smulRight v
  have hp : p v = 0 := by
    change v - ((l v)⁻¹ * l v) • v = 0
    rw [inv_mul_cancel₀ hl,one_smul,sub_self]
  have hk (a) (ha : a ∈ S) : p (f a) = f a := by
    have h₀ : l (f a) = 0 := (Submodule.mem_bot ℂ).mp (hz.le ⟨_,hw _ ha,rfl⟩)
    change f a - ((l v)⁻¹ * l (f a)) • v = _
    rw [h₀,mul_zero,zero_smul,sub_zero]
  have hd (a) (ha : a ∈ S) : p (T (f a)) = a • f a := by
    rw [he,map_add,hp,map_smul,hk a ha,zero_add]
  have ht : W ≤ W.comap (p.comp T) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change p (T (f a)) ∈ W
    rw [hd a ha]
    exact W.smul_mem a (hw a ha)
  let R : End ℂ W := (p.comp T).restrict (show ∀ x ∈ W, (p.comp T) x ∈ W from fun _ hx ↦ ht hx)
  apply R.finite_hasEigenvalue.subset
  intro a ha
  have hv' : f a ≠ 0 := by
    intro e
    apply hv
    rw [← hf a,e,map_zero,smul_zero,sub_zero]
  have hx : R.HasEigenvector a ⟨f a,hw a ha⟩ :=
    ⟨End.mem_eigenspace_iff.mpr (Subtype.ext (hd a ha)),
      fun e ↦ hv' (congrArg Subtype.val e)⟩
  exact End.hasEigenvalue_of_hasEigenvector hx

theorem singular_shift (hv : v ≠ 0) (B : ℕ → Submodule ℂ E)
    (hb : ∀ n, FiniteDimensional ℂ (B n)) (he : ∀ y, ∃ n, y ∈ B n)
    (T : End ℂ E) : ∃ a : ℂ, ¬ Function.Bijective (fun y ↦ T y - a • y) := by
  by_contra! h
  choose f hf using fun a ↦ (h a).surjective v
  have hc : (⋃ n, {a | f a ∈ B n}).Countable :=
    Set.countable_iUnion fun n ↦ by
      have := hb n
      exact (finite_shifts (fun a ↦ (h a).injective) hv f hf (B n)).countable
  have hR := hc.preimage Complex.ofReal_injective
  apply Set.not_countable_univ (α := ℝ)
  apply hR.mono
  intro t _
  change (t : ℂ) ∈ ⋃ n, {a | f a ∈ B n}
  exact Set.mem_iUnion.mpr (he (f t))

end BMSZ.AC.ClassicalOrbit
