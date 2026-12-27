import CombUnipotent.Analysis.IntegralFockDoubleConj

/-! # Lifting the polar commutator through a second covering group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.CoverData
open Heisenberg Heisenberg.Canonical.Action RootDensity Symplectic Symplectic.Two
  Positive.ClassicalRoots

variable {A U : ClassicalGroup} (a : A.CoverData) (u : U.CoverData)
  (f : A.G →* U.H) (hf : Continuous f)
  (ψ : A.native.K →* U.G) (hψ : Continuous ψ)
  (hp : ∀ k : A.native.K, U.native.cover.proj (ψ k) = f k.val)

abbrev pivot (A : ClassicalGroup) : A.native.K := A.native.inverterLift

def evaluate (p : A.native.K × A.G) :=
  ψ p.1 * adjoint U (f p.2) (ψ (pivot A)) * (ψ (pivot A))⁻¹

include u hf hψ in
theorem evaluate_cont : Continuous (evaluate f ψ) :=
  ((hψ.comp continuous_fst).mul ((u.adjoint_cont _).comp (hf.comp continuous_snd))).mul
    continuous_const

include hp in
theorem evaluate_proj (p : A.native.K × A.G) :
    U.native.cover.proj (evaluate f ψ p) = f (word (pivot A) p) := by
  rw [evaluate,map_mul,map_mul,map_inv,hp,hp,adjoint_proj,hp,word]
  simp only [map_mul,map_inv,mul_inv_rev,mul_assoc]

include u in
theorem evaluate_one (k : A.native.K) : evaluate f ψ (k,1) = ψ k := by
  change ψ k * adjoint U (f 1) (ψ (pivot A)) * (ψ (pivot A))⁻¹ = _
  rw [map_one,← map_one U.native.cover.proj,u.adjoint_of_lift,inv_one,mul_one,
    one_mul,mul_inv_cancel_right]

theorem pivot_proj : A.native.cover.proj (pivot A) = A.matrix.L := by
  apply A.matrix.rep.injective
  rw [A.matrix.rep_L]
  exact (A.native.defining_surj A.space.inverter).choose_spec

theorem pivot_central (v : A.native.K) :
    A.native.cover.proj (v.val * (pivot A).val * ((pivot A).val * v.val)⁻¹) = 1 := by
  rw [map_mul,map_inv,map_mul,map_mul,pivot_proj,mul_inv_eq_one]
  apply A.matrix.rep.injective
  rw [map_mul,map_mul,A.matrix.rep_L]
  symm
  apply Subtype.ext
  apply LinearEquiv.ext
  exact v.property.2

include a u hf hp in
theorem evaluate_same {p q : A.native.K × A.G} (h : word (pivot A) p = word (pivot A) q) :
    evaluate f ψ p = evaluate f ψ q := by
  let v : A.native.K := ⟨p.2⁻¹ * q.2,
    word_transition (j := A.native.inverterLift)
      (A.native.defining_surj A.space.inverter).choose_spec h⟩
  let j := pivot A
  let z := v*j*(j*v)⁻¹
  have hz : A.native.cover.proj z.val = 1 := pivot_central v
  have eq : q.2 = p.2 * v.val := (mul_inv_cancel_left _ _).symm
  have he : p.1 = q.1 * z := by
    apply Subtype.ext
    change p.1.val = q.1.val * z.val
    rw [← a.central hz p.2]
    apply mul_right_cancel (b := (p.2 * j.val) * (j.val * p.2)⁻¹)
    rw [← mul_assoc p.1.val,show p.1.val * (p.2 * j.val) * _ = word j q from h]
    simp only [word,eq,z,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  have hr : ψ v * ψ j * (ψ v)⁻¹ = ψ z * ψ j := by
    simp only [z,map_mul,map_inv,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  have ha : adjoint U (f p.2) (ψ z * ψ j) = ψ z * adjoint U (f p.2) (ψ j) := by
    have h₀ := a.adjoint_kernel u f hf ψ hp p.2 z hz
    obtain ⟨b,hb⟩ := U.native.cover.onto (f p.2)
    rw [← hb,u.adjoint_of_lift] at h₀
    rw [← hb,u.adjoint_of_lift,u.adjoint_of_lift]
    conv_rhs => rw [← h₀]
    simp only [mul_assoc,inv_mul_cancel_left]
  unfold evaluate
  rw [he,eq,u.adjoint_move f ψ hp,map_mul,hr,ha,mul_assoc (ψ q.1)]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.CoverData
