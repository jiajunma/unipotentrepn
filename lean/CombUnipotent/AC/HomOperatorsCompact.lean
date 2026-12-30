import CombUnipotent.AC.HomAxes
import CombUnipotent.AC.HomCompose

/-! # Polynomial substitutions with a scalar character -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer

variable {η G K : Type} [Fintype η] [DecidableEq η] [Monoid G] [Monoid K]

def substitute (A : G →* Matrix η η ℂ) : G →* End ℂ (Poly η) where
  toFun g := (Motion.apply (A g)).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro p
    change Motion.apply (A 1) p = p
    rw [map_one]
    exact Motion.identity (A := fun _ ↦ (1 : Matrix η η ℂ)) (fun i j ↦ by
      change (1 : Matrix η η ℂ) i j = _
      by_cases hij : i = j <;> simp [Matrix.one_apply,hij]) p
  map_mul' g k := by
    apply LinearMap.ext
    intro p
    change Motion.apply (A (g * k)) p = Motion.apply (A g) (Motion.apply (A k) p)
    rw [map_mul,compose_coordinates]

def twist (χ : K →* ℂ) (U : K →* End ℂ (Poly η)) :
    K →* End ℂ (Poly η) where
  toFun k := χ k • U k
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g k := by rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

omit [Fintype η] [DecidableEq η] in
theorem commute_twist (χ : K →* ℂ) (U : K →* End ℂ (Poly η)) (k : K)
    (T : End ℂ (Poly η)) (h : Commute T (U k)) : Commute T (twist χ U k) := by
  change T * (χ k • U k) = (χ k • U k) * T
  rw [mul_smul_comm,smul_mul_assoc,h.eq]

theorem substitution_commute (A : G →* Matrix η η ℂ) (B : K →* Matrix η η ℂ)
    (g : G) (k : K) (h : Commute (A g) (B k)) :
    Commute (substitute A g) (substitute B k) := by
  apply LinearMap.ext
  intro p
  change Motion.apply (A g) (Motion.apply (B k) p) =
    Motion.apply (B k) (Motion.apply (A g) p)
  rw [← compose_coordinates,← compose_coordinates,h.eq]

variable {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool)

def target (π : K →* blocks s) (χ : K →* ℂ) : K →* End ℂ (Poly (Fin N × Fin n)) :=
  twist χ ((substitute (rows s t)).comp π)

def source (π : G →* blocks t) (χ : G →* ℂ) : G →* End ℂ (Poly (Fin N × Fin n)) :=
  twist χ ((substitute (cols s t)).comp π)

theorem target_source (π : K →* blocks s) (χ : K →* ℂ)
    (τ : G →* blocks t) (ψ : G →* ℂ) (k : K) (g : G) :
    Commute (target s t π χ k) (source s t τ ψ g) := by
  apply commute_twist
  apply Commute.symm
  apply commute_twist
  exact (substitution_commute (rows s t) (cols s t) _ _ (row_col _ _ (π k) (τ g))).symm

end BMSZ.AC.TypeA.HomCompact
