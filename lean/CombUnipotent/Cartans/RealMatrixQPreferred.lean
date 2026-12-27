import CombUnipotent.Cartans.RealMatrixQInterleave
import CombUnipotent.Cartans.RealMatrixSpReading

/-! # Uniqueness of the preferred quaternionic orientation in every rank -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

open Orbit Orbit.Orientation LinearMap ClassicalSpace

def jointList (C : ClassicalSpace V) (u : Fin n → V) : Fin n × Bool → V
  | (j,false) => Complex.I • u j
  | (j,true) => C.J (u j)

def interlaced (C : ClassicalSpace V) (u : Fin n → V) :=
  jointList C u ∘ (adjacentOrder n).symm

theorem interlaced_J (hq : C.ε * C.d = -1) (u : Fin n → V) (j : Fin n)
    (b : Bool) : C.J (interlaced C u (adjacentOrder n (j,b))) =
      (if b then Complex.I else -Complex.I) • interlaced C u (adjacentOrder n (j,!b)) := by
  cases b <;> simp [interlaced,jointList,map_smulₛₗ,C.J_sq,hq,smul_smul,Complex.I_mul_I]

theorem interlaced_intertwines (hq : C.ε * C.d = -1) (u w : Fin n → V)
    {b b' : Basis (Fin (2*n)) ℂ V} (hb : ⇑b = interlaced C u) (hb' : ⇑b' = interlaced C w) :
    Intertwines C.J C.J (b.equiv b' (Equiv.refl _)).toLinearMap := by
  let f := (b.equiv b' (Equiv.refl _)).toLinearMap
  have he (i) : f (interlaced C u i) = interlaced C w i := by simp [f,← hb,← hb']
  have hs : C.J.comp f = f.comp C.J := by
    apply b.ext
    intro i
    obtain ⟨⟨j,c⟩,rfl⟩ := (adjacentOrder n).surjective i
    rw [hb,comp_apply,comp_apply,he,interlaced_J hq,interlaced_J hq,map_smul,he]
  exact fun x ↦ LinearMap.congr_fun hs x

variable [FiniteDimensional ℂ V]

theorem unique (hq : C.ε * C.d = -1)
    (b₀ : Basis (Fin (2*n)) ℂ V) {u w : Fin n → V}
    (hu : top (gram C (interlaced C u)) = 1) (hw : top (gram C (interlaced C w)) = 1)
    (F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ) : F (interlaced C w) = F (interlaced C u) := by
  obtain ⟨b,hb⟩ := basis_of_unit b₀ hu
  obtain ⟨b',hb'⟩ := basis_of_unit b₀ hw
  have hj : JSquare true C.J := JSquare.of_classical hq
  obtain ⟨r,hr,he⟩ := hj.det_positive (f := b.equiv b' (Equiv.refl _))
    (interlaced_intertwines hq u w hb hb')
  rw [basis_sign] at he
  rw [← hb] at hu ⊢
  rw [← hb'] at hw ⊢
  rcases unit_sign b hu hw with h|h
  · exact (wedge_iff b b').mpr h F
  · have hh := congrArg Complex.re (he.symm.trans h)
    simp at hh; linarith

end BMSZ.Counting.RealMatrix.QuaternionOrientation
