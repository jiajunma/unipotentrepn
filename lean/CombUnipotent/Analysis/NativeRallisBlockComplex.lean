import CombUnipotent.Analysis.NativeRallisBlockParabolic

/-! # The complex Siegel plane and the two auxiliary operators -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

open NativePlane (enc sign sign_complex epsilon_sign cases_sign)

theorem enc_generator (i x) :
    (enc C₀) (MatrixCoordinates.generator R i x) =
      p.forms.aux (i,false) ((enc C₀) x) := by
  apply WithLp.ofLp_injective
  exact (p.generators i x).symm

theorem enc_stable (i x) (hx : (enc C₀) x ∈ (hilbertPlane p.Y).range) :
    (enc C₀) (MatrixCoordinates.generator R i x) ∈ (hilbertPlane p.Y).range := by
  rw [p.enc_generator]
  exact p.forms.plane_stable (i,false) _ hx

/-- The complex plane in the defining module, with its native complex structure. -/
def X : Submodule ℂ R.V where
  carrier := {x | (enc C₀) x ∈ (hilbertPlane p.Y).range}
  zero_mem' := by
    change enc C₀ 0 ∈ (hilbertPlane p.Y).range
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    change (enc C₀) (x+y) ∈ (hilbertPlane p.Y).range
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro a x hx
    change (enc C₀) x ∈ (hilbertPlane p.Y).range at hx
    have hi : (enc C₀) (Complex.I • x) ∈ (hilbertPlane p.Y).range := p.enc_stable false x hx
    change (enc C₀) (a • x) ∈ (hilbertPlane p.Y).range
    rw [← Complex.re_add_im a,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
      map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hi)

def E : p.X ≃ₗ[ℝ] ↥(hilbertPlane p.Y).range where
  toFun x := ⟨(enc C₀) x,x.prop⟩
  invFun x := ⟨(enc C₀).symm x,by
    change (enc C₀) ((enc C₀).symm x.val) ∈ (hilbertPlane p.Y).range
    rw [LinearEquiv.apply_symm_apply]
    exact x.prop⟩
  left_inv x := Subtype.ext ((enc C₀).symm_apply_apply _)
  right_inv x := Subtype.ext ((enc C₀).apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add (enc C₀) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (enc C₀) a x.val)

def J : p.X →ₗ⋆[ℂ] p.X where
  toFun x := ⟨R.space.J x,p.enc_stable true x.val x.prop⟩
  map_add' x y := Subtype.ext (map_add R.space.J x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ R.space.J a x.val)

theorem conj_square (x : p.X) : p.J (p.J x) = sign U • x := by
  have ha : A.space.ε * A.space.d = U.space.ε * U.space.d := by
    rw [A.native.matched.eps,A.native.matched.d,U.native.matched.eps,U.native.matched.d]
    simp only [Polar.Lie.sign,Polar.Lie.diagonal,Polar.Lie.grading,F.d.src,F.d.tgt]
  apply Subtype.ext
  change R.space.J (R.space.J x.val) = sign U • x.val
  apply F.d.space.e.injective
  rw [← Complex.coe_smul,sign_complex,map_smul,F.d.space.real,F.d.space.real]
  exact Prod.ext ((A.space.J_sq _).trans (congrArg (fun a : ℂ ↦ a • _) ha)) (U.space.J_sq _)

open Siegel
abbrev datum := p.forms.planeDatum p.space (p.splitCoordinates.middle p.space p.form)

theorem axis_I : p.datum.a (false,false) = complexI p.E := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  rw [complexI_apply]
  apply Subtype.ext
  exact (p.enc_generator false x.val).symm

theorem axis_J : p.datum.a (true,false) = conjugationJ p.E p.J := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  rw [conjugationJ_apply]
  apply Subtype.ext
  exact (p.enc_generator true x.val).symm

theorem op_cancel (i x) : p.datum.a (i,true) (p.datum.a (i,false) x) = x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext ((C.axis p.metric₁ i).symm_apply_apply x.val.ofLp.1)
    ((C'.axis p.metric₂ i).symm_apply_apply x.val.ofLp.2)

theorem inverse_I : p.datum.a (false,true) = -complexI p.E := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  have h := p.op_cancel false (p.E (Complex.I • x))
  rw [p.axis_I,complexI_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,map_neg] at h
  change _ = -(complexI p.E (p.E x))
  rw [complexI_apply,← h,neg_neg]

theorem inverse_J : p.datum.a (true,true) = sign U • conjugationJ p.E p.J := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := p.E.surjective v
  have h := p.op_cancel true (p.E (p.J x))
  rw [p.axis_J,conjugationJ_apply,p.conj_square,map_smul,map_smul] at h
  change _ = sign U • conjugationJ p.E p.J (p.E x)
  rw [conjugationJ_apply,← h,smul_smul]
  rcases cases_sign (U := U) with h'|h' <;> simp [h']

attribute [local instance] locally
open WittParabolic.Coordinates

def paper : p.datum.Paper p.X where
  e := p.E
  J := p.J
  s := sign U
  sign := cases_sign
  square := p.conj_square
  imag := ⟨(false,false),p.axis_I⟩
  conj := ⟨(true,false),p.axis_J⟩
  span := by
    rintro ⟨_|_,_|_⟩
    · exact ⟨0,1,0,0,by simp [p.axis_I]⟩
    · exact ⟨0,-1,0,0,by simp [p.inverse_I]⟩
    · exact ⟨0,0,1,0,by simp [p.axis_J]⟩
    · exact ⟨0,0,sign U,0,by simp [p.inverse_J]⟩

theorem small_ker : IsCompact (p.W.small.subtype.ker : Set p.W.small) := by
  rw [(MonoidHom.ker_eq_bot_iff _).mpr p.W.small.subtype_injective,Subgroup.coe_bot]
  exact isCompact_singleton

theorem locally_small : LocallyCompactSpace p.W.small := p.closed.locallyCompactSpace

theorem locally_large : LocallyCompactSpace p.large := p.closed_large.locallyCompactSpace

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
