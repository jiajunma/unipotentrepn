import CombUnipotent.Orbit.PrimitiveSpace
import CombUnipotent.Orbit.FormClassification
import CombUnipotent.Orbit.JordanSimilarity

/-! # Simultaneously matching the primitive real spaces -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap Hermitian ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {T : Module.End ℂ V} {U : Module.End ℂ W}
  {h : RealElement C T} {k : RealElement D U}
  {P : Submodule ℂ V} {Q : Submodule ℂ W} {n m : ℕ}

/-- A matching by isometries at each length, before imposing
orthogonality between the strings. -/
structure RealMatch (h : RealElement C T) (k : RealElement D U) extends Match T U where
  source : ∀ i, RealHead h i (H i)
  target : ∀ i, RealHead k i (K i)
  iso : ∀ i, Preserves (source i).space (target i).space (e i)

theorem match_of_pairs (he : C.ε = D.ε) (hd : C.d = D.d) (hp : ∀ i, h.pair i = k.pair i) :
    Nonempty (RealMatch h k) := by
  choose H hh using fun i ↦ real_head h i
  choose K hk using fun i ↦ real_head k i
  have hm (i : ℕ) : ∃ e, CartanIso (hh i).space (hk i).space e := by
    refine (cartan_classification (congrArg (· * (-1)^i) he)
      (congrArg (· * (-1)^i) hd)).mpr ?_
    rw [(hh i).signature,(hk i).signature,hp]
  choose e he' using hm
  exact ⟨⟨H,K,fun i ↦ (hh i).toHead,fun i ↦ (hk i).toHead,e⟩,hh,hk,
    fun i ↦ (he' i).toPreserves⟩

namespace RealMatch

variable (A : RealMatch h k) {f : V ≃ₗ[ℂ] W}

/-- Check commutation with the real structure only on the generators. -/
theorem real (ht : T^m = 0) (hf : ∀ x, U (f x) = f (T x))
    (hb : ∀ i (x : A.H i), f x = A.e i x) :
    ∀ x, D.J (f x) = f (C.J x) := by
  let R : Submodule ℂ V := ker (D.J.comp f.toLinearMap - f.toLinearMap.comp C.J)
  have hr (x) : x ∈ R ↔ D.J (f x) = f (C.J x) := by
    simp only [R,mem_ker,LinearMap.sub_apply,comp_apply,LinearEquiv.coe_toLinearMap,sub_eq_zero]
  have hi (x) (hx : x ∈ R) : T x ∈ R := by
    rw [hr,← hf,h.real,← hf,k.real,(hr x).mp hx]
  have hl (i : ℕ) : A.H i ≤ R := by
    intro x hx
    let u : A.H i := ⟨x,hx⟩
    rw [hr]
    change D.J (f u) = f ((A.source i).space.J u)
    rw [hb,hb]
    exact congrArg Subtype.val ((A.iso i).real u)
  have he := spans A.left ht hi (fun i _ ↦ hl i)
  exact fun x ↦ (hr x).mp (by rw [he]; trivial)

theorem primitive (n : ℕ) (x y : A.H n) :
    D.B ((U^n) (A.e n x)) (A.e n y) = C.B ((T^n) x) y := by
  have hh := (A.iso n).form x y
  change (A.target n).pairing (A.e n x) (A.e n y) = (A.source n).pairing x y at hh
  rw [RealHead.pairing_apply,RealHead.pairing_apply] at hh
  exact mul_left_cancel₀ (by simp) hh

end RealMatch
end BMSZ.Orbit.Jordan
