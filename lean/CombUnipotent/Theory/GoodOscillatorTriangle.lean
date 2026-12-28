import CombUnipotent.Theory.GoodOscillatorWords

/-! # Opposite Harish-Chandra projections and the two shifts by rho -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.RootDensity
variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B}

structure Triangle (g : Submodule ℂ B) (n : ℕ) where
  upper : Submodule ℂ B
  lower : Submodule ℂ B
  torus : Submodule ℂ B
  pos : upper ≤ g
  neg : lower ≤ g
  diag : torus ≤ g
  decompose : ∀ x ∈ g, ∃ p : upper, ∃ m : lower, ∃ t : torus,
    x = p.val + m.val + t.val
  coordinates : torus →ₗ[ℂ] Fin n → ℂ
  rho : torus →ₗ[ℂ] ℂ

namespace Triangle

variable {n : ℕ} (T : Triangle g n)

theorem vanishing (h : ∀ x ∈ g, ∀ y ∈ g, x*y-y*x ∈ g)
    (hgen : Algebra.adjoin ℂ (g : Set B) = ⊤) (F : Module.Dual ℂ B) (h1 : F 1 = 0)
    (hp : ∀ (p : T.upper) x, F (p.val*x) = 0)
    (hm : ∀ (m : T.lower) x, F (x*m.val) = 0)
    (ht : ∀ (t : T.torus) x, F x = 0 → F (t.val*x) = 0) (x : B) : F x = 0 := by
  have hz (k : ℕ) : ∀ xs : List g, xs.length ≤ k → F (prod xs) = 0 := by
    induction k with
    | zero =>
      intro xs hxs
      have : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hxs)
      rwa [this,prod_nil]
    | succ k ih =>
      rintro (_ | ⟨y,ys⟩) hlen
      · exact h1
      obtain ⟨p,m,t,he⟩ := T.decompose y.val y.prop
      have hl : ys.length ≤ k := Nat.le_of_succ_le_succ hlen
      have he' := commute_through h F k ih ⟨m.val,T.neg m.prop⟩ (hm m) [] ys (by simpa)
      rw [prod_nil,one_mul] at he'
      rw [prod_cons,he,add_mul,add_mul,map_add,map_add,hp,he',ht _ _ (ih ys hl),
        zero_add,zero_add]
  exact zero_of_words hgen F (fun xs ↦ hz _ xs le_rfl) x

def weight (param : List ℂ) (t : T.torus) : ℂ :=
  ∑ i : Fin n, param.getD i.val 0 * T.coordinates t i

theorem weight_neg (param : List ℂ) (t : T.torus) :
    T.weight (param.map Neg.neg) t = -T.weight param t := by
  have h (j : ℕ) : (param.map Neg.neg).getD j 0 = -param.getD j 0 := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases param[j]? <;> simp
  simp only [weight,h,neg_mul,Finset.sum_neg_distrib]

/-- Ordinary evaluations in opposite Borels. The spectral labels are
lambda and minus lambda. Both formulas use the same chosen positive rho. -/
structure Evaluations (param : List ℂ) where
  forward : Module.Dual ℂ B
  backward : Module.Dual ℂ B
  first : forward 1 = 1
  second : backward 1 = 1
  pos : ∀ (p : T.upper) x, forward (x * p.val) = 0
  neg : ∀ (m : T.lower) x, forward (m.val * x) = 0
  opposite_pos : ∀ (p : T.upper) x, backward (p.val * x) = 0
  opposite_neg : ∀ (m : T.lower) x, backward (x * m.val) = 0
  shift : ∀ (t : T.torus) x, forward (x * t.val) =
    (T.weight param t - T.rho t) * forward x
  opposite_shift : ∀ (t : T.torus) x, backward (t.val * x) =
    (T.weight (param.map Neg.neg) t + T.rho t) * backward x

end Triangle

end BMSZ.Theory.GoodOscillator
