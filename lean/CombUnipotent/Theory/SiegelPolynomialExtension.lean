import CombUnipotent.Theory.SiegelPolynomialColumns

/-! # Linear choice of smooth holomorphic extensions -/

noncomputable section

namespace BMSZ.Theory.SiegelPolynomial
open scoped ContDiff Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open GoodIntegral.OscillatorChoice.Rallis.Tube

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ}

/-- Restriction of a smooth holomorphic function on the full matrix space. -/
structure Extends (f : H Q → ℂ) (P : Mat m → ℂ) : Prop where
  smooth : ContDiff ℂ ∞ P
  eqn : ∀ Y, P Y.val = f Y

def ambient (m : ℕ) : Submodule ℂ (Mat m → ℂ) where
  carrier := {P | ContDiff ℂ ∞ P}
  zero_mem' := by
    change ContDiff ℂ ∞ (fun _ : Mat m ↦ (0:ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℂ ∞ f at hf
    change ContDiff ℂ ∞ g at hg
    exact hf.add hg
  smul_mem' c P hf := by
    change ContDiff ℂ ∞ P at hf
    exact (contDiff_const (c := c)).mul hf

def restrict (Q : Form (Fin m) b) : ambient m →ₗ[ℂ] (H Q → ℂ) :=
  (LinearMap.funLeft ℂ ℂ Subtype.val).comp (ambient m).subtype

abbrev Holomorphic (Q : Form (Fin m) b) := LinearMap.range (restrict Q)

theorem Extends.mem (h : Extends f P) : f ∈ Holomorphic Q :=
  ⟨⟨P,h.smooth⟩,funext h.eqn⟩

theorem Expression.extend (h : Expression f) : ∃ P, Extends f P := by
  induction h with
  | const c => exact ⟨fun _ ↦ c,contDiff_const,fun _ ↦ rfl⟩
  | entry i j =>
    exact ⟨fun Y ↦ Y i j,(Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.contDiff,
      fun _ ↦ rfl⟩
  | add _ _ hf hg =>
    obtain ⟨F,u⟩ := hf
    obtain ⟨G,v⟩ := hg
    exact ⟨_,u.smooth.add v.smooth,fun a ↦ congrArg₂ (· + ·) (u.eqn a) (v.eqn a)⟩
  | mul _ _ hf hg =>
    obtain ⟨F,u⟩ := hf
    obtain ⟨G,v⟩ := hg
    exact ⟨_,u.smooth.mul v.smooth,fun a ↦ congrArg₂ (· * ·) (u.eqn a) (v.eqn a)⟩

theorem Expression.mem (h : Expression f) : f ∈ Holomorphic Q := h.extend.choose_spec.mem

theorem choice (Q : Form (Fin m) b) :
    ∃ t : (H Q → ℂ) →ₗ[ℂ] ambient m, ∀ f ∈ Holomorphic Q, restrict Q (t f) = f := by
  let r := (restrict Q).rangeRestrict
  have hr : LinearMap.range r = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨s,hs⟩ := r.exists_rightInverse_of_surjective hr
  obtain ⟨t,ht⟩ := s.exists_extend
  refine ⟨t,fun f hf ↦ ?_⟩
  let v : Holomorphic Q := ⟨f,hf⟩
  have he : t f = s v := DFunLike.congr_fun ht v
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hs v)

def lift (Q : Form (Fin m) b) := (choice Q).choose

theorem computes (h : f ∈ Holomorphic Q) : Extends f (lift Q f).val :=
  ⟨(lift Q f).prop,fun Y ↦ congrFun ((choice Q).choose_spec f h) Y⟩

end BMSZ.Theory.SiegelPolynomial
