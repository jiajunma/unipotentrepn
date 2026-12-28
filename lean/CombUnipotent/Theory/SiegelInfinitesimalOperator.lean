import CombUnipotent.Theory.SiegelInfinitesimalAxis

/-! # The complexified infinitesimal operators and independence of extensions -/

noncomputable section

namespace BMSZ.Theory.SiegelInfinitesimal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

theorem add (s : Bool) (X Y Z : Mat m) (P : Mat m → ℂ) :
    δ s (X+Y) P Z = δ s X P Z + δ s Y P Z := by
  cases s <;> simp [δ,motion,mul_add,add_mul]

theorem smul (s : Bool) (c : ℂ) (X Z : Mat m) (P : Mat m → ℂ) :
    δ s (c • X) P Z = c • δ s X P Z := by
  cases s <;> simp [δ,motion]

theorem intrinsic (hu : Q.Jᴴ = Q.T) (s : Bool) (hx : Q.sharp X = -X)
    {T} (hp : Extends f P) (ht : Extends f T) (A : H Q) :
    δ s X P A.val = δ s X T A.val := by
  have h : ∀ Y, Real Q Y → δ s Y P A.val = δ s Y T A.val :=
    fun _ hy ↦ (derivative s hy A hp).unique (derivative s hy A ht)
  obtain ⟨Y,W,hy,hw,e,he⟩ := Q.decompose hu X
  rw [e,add,add,smul,smul,h Y ⟨hy,(he hx).1⟩,h W ⟨hw,(he hx).2⟩]

theorem smooth_lift (Q : Form (Fin m) b) (f : H Q → ℂ) :
    ContDiff ℂ ∞ (SiegelPolynomial.lift Q f).val :=
  (SiegelPolynomial.lift Q f).prop

/-- On holomorphically extendible functions the differential in a skew
direction is intrinsic. Elsewhere the linear extension is immaterial. -/
def D (Q : Form (Fin m) b) (s : Bool) : Mat m →ₗ[ℂ] End ℂ (H Q → ℂ) :=
  LinearMap.mk₂ ℂ (fun X f A ↦ δ s X (SiegelPolynomial.lift Q f).val A.val)
    (fun X Y f ↦ funext fun A ↦ add _ _ _ _ _)
    (fun c X f ↦ funext fun A ↦ smul _ _ _ _ _)
    (by
      intro X f g
      ext1 A
      rw [map_add]
      unfold δ
      simp only [Submodule.coe_add,Pi.add_apply]
      erw [fderiv_add ((smooth_lift Q f).differentiable (by simp) A.val)
        ((smooth_lift Q g).differentiable (by simp) A.val)]
      rfl)
    (by
      intro c X f
      ext1 A
      rw [map_smul]
      unfold δ
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply]
      erw [fderiv_const_smul ((smooth_lift Q f).differentiable (by simp) A.val) c]
      rfl)

theorem applies (hu : Q.Jᴴ = Q.T) (s : Bool) (hx : Q.sharp X = -X)
    (hp : Extends f P) : Extends (D Q s X f) (δ s X P) :=
  ⟨regular s X hp.smooth,intrinsic hu s hx hp (computes hp.mem)⟩

theorem holomorphic (Q : Form (Fin m) b) (s : Bool) (X : Mat m) (f : H Q → ℂ) :
    D Q s X f ∈ Holomorphic Q :=
  Extends.mem (P := δ s X (SiegelPolynomial.lift Q f).val)
    ⟨regular s X (smooth_lift Q f),fun _ ↦ rfl⟩

end BMSZ.Theory.SiegelInfinitesimal
