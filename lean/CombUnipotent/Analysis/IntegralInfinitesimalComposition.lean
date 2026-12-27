import CombUnipotent.Analysis.IntegralInfinitesimalJet

/-! # Composition of polynomial differentials -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {ι : Type*} {x v : ι → ℂ} {L : MvPolynomial ι ℂ → ℂ}

variable {κ : Type*} (u : κ → MvPolynomial ι ℂ) {y w : κ → ℂ}

theorem eval_substitution (hu : ∀ i, eval x (u i) = y i) (p : MvPolynomial κ ℂ) :
    eval x (aeval u p) = eval y p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,show algebraMap ℂ (MvPolynomial ι ℂ) c = C c from rfl,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,aeval_X,hu,map_mul,eval_X]

theorem Jet.substitute (h : Jet x v L) (hu : ∀ i, eval x (u i) = y i)
    (hw : ∀ i, L (u i) = w i) :
    Jet y w (fun p ↦ L (aeval u p)) where
  const := fun c ↦ by rw [aeval_C]; exact h.const c
  coord := fun i ↦ by rw [aeval_X]; exact hw i
  add := fun p q ↦ by rw [map_add,h.add]
  mul := fun p q ↦ by rw [map_mul,h.mul,eval_substitution u hu,eval_substitution u hu]

theorem Jet.plus {w L'} (h : Jet x v L) (h' : Jet x w L') :
    Jet x (v+w) (fun p ↦ L p + L' p) where
  const := fun c ↦ by rw [h.const,h'.const,zero_add]
  coord := fun i ↦ by rw [h.coord,h'.coord]; rfl
  add := fun p q ↦ by rw [h.add,h'.add]; abel
  mul := fun p q ↦ by rw [h.mul,h'.mul]; ring

def direction (x v : ι → ℂ) (p : MvPolynomial ι ℂ) : ℂ :=
  eval x (mkDerivation ℂ (fun i ↦ C (v i)) p)

theorem jet_direction (x v : ι → ℂ) : Jet x v (direction x v) :=
  jet_eval _ (by intro i; rw [mkDerivation_X,eval_C])

theorem direction_add (x v w : ι → ℂ) (p : MvPolynomial ι ℂ) :
    direction x (v+w) p = direction x v p + direction x w p :=
  congrFun ((jet_direction x (v+w)).ext ((jet_direction x v).plus (jet_direction x w))) p

theorem direction_zero (x : ι → ℂ) (p : MvPolynomial ι ℂ) : direction x 0 p = 0 := by
  have h := direction_add x 0 0 p
  rw [zero_add] at h
  exact (add_eq_left.mp h.symm)

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
