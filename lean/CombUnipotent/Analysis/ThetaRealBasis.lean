import CombUnipotent.Analysis.CartanOrthogonalGram
import CombUnipotent.Analysis.CartanOrthogonalWeights
import CombUnipotent.Classical.Weights

/-! # Real orthonormal axes and the complex trace identities -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie

open ClassicalSpace RootDensity LinearMap Finset
open scoped Classical ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {R : Signature}

def compactReal (C : ClassicalSpace V) : Submodule ℝ (Module.End ℂ V) where
  carrier := {A | A ∈ real C ∧ C.theta A = A}
  zero_mem' := ⟨(real C).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨(real C).add_mem hx hy,by rw [map_add,hx',hy']⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨(real C).smul_mem c hx,by rw [LinearMap.map_smul_of_tower,hx']⟩

variable [FiniteDimensional ℂ V]

theorem real_axes (R : Signature) (M : Submodule ℝ (Module.End ℂ V)) (hM : M ≤ real C) :
    ∃ a : Fin (Module.finrank ℝ M) → real C, (∀ i, (a i).val ∈ M) ∧
      (∀ i j, hs C R (a i).val (a j).val = if i = j then 1 else 0) ∧
      ∀ x ∈ M, ∑ i, hs C R (a i).val x • (a i).val = x := by
  let m := Module.finrank ℝ M
  let b := Module.finBasis ℝ M
  have h := b.linearIndependent.map' M.subtype M.ker_subtype
  obtain ⟨v,hv,hm,he⟩ := Gram.adapt (hs C R) (fun _ : Fin m ↦ M) hs_symm
    (fun _ _ hx ↦ hs_pos R (hM hx)) (fun _ _ _ _ _ hy ↦ M.smul_mem _ hy)
    _ h (fun i ↦ (b i).property) univ
  let w : Fin m → M := fun i ↦ ⟨v i,hm i⟩
  have hw : LinearIndependent ℝ w := LinearIndependent.of_comp M.subtype hv
  let L : (Fin m → ℝ) →ₗ[ℝ] M := {
    toFun x := ∑ i, x i • w i
    map_add' x y := by simp [add_smul,sum_add_distrib]
    map_smul' a x := by simp [smul_sum,mul_smul] }
  have hl : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun x hx ↦ funext (Fintype.linearIndependent_iff.mp hw x hx))
  have hdim : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ M := by simp [m]
  have hL := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hl
  have e (i j) := he i (mem_univ _) j (mem_univ _)
  refine ⟨fun i ↦ ⟨v i,hM (hm i)⟩,hm,e,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := hL ⟨x,hx⟩
  have hf : ∑ i, t i • v i = x := by
    have hh := congrArg M.subtype ht
    simpa only [L,coe_mk,AddHom.coe_mk,map_sum,map_smul,Submodule.subtype_apply,w] using hh
  have hco (i) : hs C R (v i) x = t i := by
    rw [← hf,map_sum]
    simp [map_smul,e]
  change ∑ i, hs C R (v i) x • v i = x
  simp only [hco,hf]

theorem trace_compact_real {x y : Module.End ℂ V} (hx : x ∈ compactReal C)
    (hy : y ∈ compactReal C) : (trace ℂ V (x*y)).im = 0 := by
  obtain ⟨b,hb⟩ := C.exists_trace_basis
  have he : conj (trace ℂ V (x*y)) = trace ℂ V (x*y) := by
    conv_lhs => rw [trace_mul_comm, hb,map_sum]
    rw [hb (x*y)]
    apply sum_congr rfl
    intro i _
    rw [mul_apply_eq_comp,mul_apply_eq_comp,
      C.compact_skew (C.mem_k.mpr ⟨hy.1.1,hy.2⟩) hy.1.2,
      C.compact_skew (C.mem_k.mpr ⟨hx.1.1,hx.2⟩) hx.1.2,map_neg,map_neg,neg_neg,C.h_conj]
  exact neg_eq_self.mp (congrArg Complex.im he)

theorem trace_compact_pair {x y : Module.End ℂ V} (hx : x ∈ compactReal C)
    (hy : y ∈ compactReal C) :
    trace ℂ V (x*y) = (-(mass R) * hs C R x y : ℝ) := by
  rw [hs_apply,hx.2]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h := (mass_pos R).ne'
    field_simp
  · rw [trace_compact_real hx hy,Complex.ofReal_im]

end BMSZ.Analysis.Polar.Lie
