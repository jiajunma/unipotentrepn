import CombUnipotent.Theory.SiegelRankOneVacuum

/-! # Weight multiplicity in scalar sections and the first step of the theta ladder -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : ClassicalGroup.Family A U R s xs q}

variable {k : Cases s xs} {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)

abbrev Compact (R : ClassicalGroup) {X : Type} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] (ρ : R.G → X →L[ℂ] X) :=
  Core R.native.K.subtype (det R) ρ

variable (D : Compact R L.τ)

theorem restriction {n : ℤ} {v : D.V} (he : D.alg.Weight n v) (a : R.native.K) :
    B.compact v.val a = det R a ^ n * B.compact v.val 1 := by
  rw [← B.translate,(D.weight n v).mp he,map_smul]
  rfl

include B in
theorem thin : D.alg.Thin := by
  have h (n : ℤ) (x : D.V) (hx : D.alg.Weight n x) (hz : B.compact x.val 1 = 0) : x = 0 := by
    apply Subtype.ext
    apply B.inj
    rw [Submodule.coe_zero,map_zero]
    exact ContinuousMap.ext fun a ↦ by rw [restriction B D hx,hz,mul_zero]; rfl
  intro n x y hx hy hn
  have hu : B.compact x.val 1 ≠ 0 := fun he ↦ hn (h _ x hx he)
  refine ⟨B.compact y.val 1 / B.compact x.val 1,?_⟩
  apply Subtype.ext
  apply B.inj
  rw [Submodule.coe_smul_of_tower,map_smul]
  apply ContinuousMap.ext
  intro a
  rw [smul_apply,smul_eq_mul,restriction B D hx a,restriction B D hy a]
  field_simp

/-- No fixed vector on an upper theta quotient, a compact-group condition. -/
def NoFixed (F : ClassicalGroup.Family A U R s xs q) (i : Cases s xs) : Prop :=
  ∀ x, (∀ a : R.native.K, F.action i a.val x = x) → x = 0

variable (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (ht : Plain F) (i : Cases s xs) (C : Compact R (F.action i))

include hc hk ht hs in
theorem extremal (h : NoFixed F i) : ∃ x, C.alg.Extremal (direction i) x := by
  let x : C.V := ⟨vector F i,C.contains (determinant hc hk i ht)⟩
  have hw : C.alg.Weight (sign (direction i)) x :=
    (C.weight _ x).mpr (determinant hc hk i ht)
  refine ⟨x,⟨fun he ↦ nonvanishing i F hs (congrArg Subtype.val he),hw,?_⟩⟩
  have he := C.alg.shift (!(direction i)) _ _ hw
  rw [show sign (direction i) + sign (!(direction i)) = 0 by cases direction i <;> decide] at he
  apply Subtype.ext
  apply h
  intro a
  simpa using (C.weight _ _).mp he a

end BMSZ.Theory.SiegelRankOne
