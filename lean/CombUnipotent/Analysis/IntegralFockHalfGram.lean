import CombUnipotent.Analysis.IntegralFockHalfAxis

/-! # Positivity and uniqueness in the compact commutator presentation -/

noncomputable section
namespace BMSZ.ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n m : ℕ} {a b : C.realGroup}

include n m in
theorem PositiveDiagonal.square_unique (D : PositiveDiagonal a n) (F : PositiveDiagonal b m)
    (h : a * a = b * b) : a = b := by
  let E : PositiveDiagonal (b*b) m := ⟨F.b,fun i ↦ (F.d i)^2,
    fun i ↦ pow_pos (F.pos i) _,fun i ↦ by
      change b.val (b.val _) = _
      rw [F.eigen,map_smul,F.eigen,smul_smul,Complex.ofReal_pow,pow_two]⟩
  have e (i) : (b*b).val (D.b i) = (((D.d i)^2:ℝ) : ℂ) • D.b i := by
    rw [← h]
    change a.val (a.val _) = _
    rw [D.eigen,map_smul,D.eigen,smul_smul,Complex.ofReal_pow,pow_two]
  have hsq (r : ℝ) (hr : 0 < r) : (r^2)^(1/2:ℝ) = r := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hr.le]
  have h₁ : E.scale (1/2) = a.val.toLinearMap := by
    apply D.b.ext
    intro i
    rw [E.scale_eigen _ _ _ (e i),hsq _ (D.pos _),LinearEquiv.coe_toLinearMap,D.eigen]
  have h₂ : E.scale (1/2) = b.val.toLinearMap := by
    apply F.b.ext
    intro i
    exact (E.scale_basis _ i).trans (by change (↑((F.d i^2)^(1/2:ℝ)):ℂ) • F.b i = _
                                        rw [hsq _ (F.pos _),LinearEquiv.coe_toLinearMap,F.eigen])
  exact Subtype.ext (LinearEquiv.toLinearMap_injective (h₁.symm.trans h₂))

variable [FiniteDimensional ℂ V]

theorem gram_compact_unique {x y : C.realGroup} (ha : a.val ∈ C.compactGroup)
    (hb : b.val ∈ C.compactGroup) (h : a * C.polarGram x = b * C.polarGram y) :
    C.polarGram x = C.polarGram y := by
  obtain ⟨e,v,hv,he⟩ := C.polar_spectrum x
  obtain ⟨f,w,hw,hf⟩ := C.polar_spectrum y
  exact PositiveDiagonal.square_unique ⟨e,v,hv,he⟩ ⟨f,w,hw,hf⟩
    ((polarGram_of_compact ha (C.inverter_conj _ (C.polarGram_symmetric x))).symm.trans
      ((congrArg C.polarGram h).trans
        (polarGram_of_compact hb (C.inverter_conj _ (C.polarGram_symmetric y)))))

end BMSZ.ClassicalSpace

namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open ClassicalSpace Kernel

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {G : Type*} [Group G] {π : G →* C.realGroup} {j : compact π} (hj : π j = C.inverter)

include hj in
theorem word_gram (p : compact π × G) :
    C.inverter⁻¹ * π (word j p) * C.inverter = π p.1 * C.polarGram (π p.2)⁻¹ := by
  have h : C.inverter⁻¹ * π p.1.val = π p.1.val * C.inverter⁻¹ :=
    (Commute.inv_left (show Commute C.inverter (π p.1.val) from
      Subtype.ext (LinearEquiv.ext p.1.property.2))).eq
  rw [word,map_mul,map_inv,map_mul,map_mul,map_mul,hj,← mul_assoc,← mul_assoc,h]
  simp only [polarGram,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

include hj in
theorem word_transition [FiniteDimensional ℂ V] {p q : compact π × G}
    (h : word j p = word j q) : p.2⁻¹ * q.2 ∈ compact π := by
  have e := word_gram hj p
  rw [h,word_gram hj] at e
  have eq := gram_compact_unique (a := π q.1.val) (b := π p.1.val)
    q.1.property p.1.property e
  simp only [polarGram,inv_inv,mul_assoc] at eq
  have eq' := mul_left_cancel eq
  have h' : C.inverter * π (p.2⁻¹ * q.2) = π (p.2⁻¹ * q.2) * C.inverter := by
    rw [map_mul,map_inv]
    apply mul_right_cancel (b := (π q.2)⁻¹)
    apply mul_left_cancel (a := π p.2)
    simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using eq'.symm
  exact ⟨(π _).property,fun x ↦ congrArg (fun u : C.realGroup ↦ u.val x) h'⟩

end BMSZ.Analysis.Heisenberg.Canonical.Action
