import CombUnipotent.Analysis.IntegralJacobianReduced

/-! # First-order evaluation of polynomials, including corank-one determinants -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {ι : Type*} {x v : ι → ℂ} {L : MvPolynomial ι ℂ → ℂ}

structure Jet (x v : ι → ℂ) (L : MvPolynomial ι ℂ → ℂ) : Prop where
  const : ∀ c, L (C c) = 0
  coord : ∀ i, L (X i) = v i
  add : ∀ f g, L (f+g) = L f + L g
  mul : ∀ f g, L (f*g) = eval x f * L g + eval x g * L f

theorem Jet.zero (h : Jet x v L) : L 0 = 0 := by simpa using h.const 0

theorem Jet.sum (h : Jet x v L) {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℂ) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,h.add,ih,Finset.sum_insert hi]

theorem Jet.int (h : Jet x v L) (n : ℤ) : L (n : MvPolynomial ι ℂ) = 0 := by
  rw [← map_intCast (C : ℂ →+* MvPolynomial ι ℂ),h.const]

theorem Jet.ext (h : Jet x v L) {F} (g : Jet x v F) : L = F := by
  funext p
  induction p using MvPolynomial.induction_on with
  | C c => rw [h.const,g.const]
  | add p q hp hq => rw [h.add,g.add,hp,hq]
  | mul_X p i hp => rw [h.mul,g.mul,hp,h.coord,g.coord]

theorem jet_eval (D : Jacobian.VectorField ι) (hd : ∀ i, eval x (D (X i)) = v i) :
    Jet x v (fun p ↦ eval x (D p)) where
  const := fun c ↦ by rw [show D (C c) = 0 from D.map_algebraMap c,map_zero]
  coord := hd
  add := fun _ _ ↦ by rw [map_add,map_add]
  mul := fun _ _ ↦ by rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

theorem jet_ann {I : Ideal (MvPolynomial ι ℂ)} {A : Module.Dual ℂ (MvPolynomial ι ℂ)}
    (h : A ∈ Jacobian.ann I x) :
    Jet x (Jacobian.coords x A) (fun p ↦ A (Jacobian.offset x p)) where
  const := by intro c; simp [Jacobian.offset]
  coord := fun _ ↦ rfl
  add := fun f g ↦ by
    rw [← map_add]
    congr 1
    rw [Jacobian.offset,Jacobian.offset,Jacobian.offset,map_add,map_add]
    abel
  mul := Jacobian.leibniz h

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem Jet.det (h : Jet x v L) (M : Matrix κ κ (MvPolynomial ι ℂ)) (o : κ)
    (hz : ∀ i, eval x (M i o) = 0)
    (hu : ∀ i j, j ≠ o → eval x (M i j) = if i=j then 1 else 0) :
    L M.det = L (M o o) := by
  classical
  rw [Matrix.det_apply',h.sum,Finset.sum_eq_single (1 : Equiv.Perm κ)]
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o),h.mul,hz,zero_mul,zero_add,map_prod,
      Finset.prod_eq_one,one_mul]
    intro i hi
    rw [hu _ _ (Finset.mem_erase.mp hi).1,ite_eq_left rfl]
  · intro σ _ hs
    have hm : ∃ j, j ≠ o ∧ σ j ≠ j := by
      by_contra! he
      apply hs
      ext j
      change σ j = j
      by_cases hj : j = o
      · subst j
        by_contra ho
        exact ho (σ.injective (he (σ o) ho))
      exact he j hj
    obtain ⟨j,hj,hσ⟩ := hm
    rw [h.mul,h.int,mul_zero,add_zero,← Finset.mul_prod_erase _ _ (Finset.mem_univ o),h.mul,
      hz,zero_mul,zero_add,map_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (by rw [hu _ _ hj,ite_eq_right hσ]),
      zero_mul,mul_zero]
  · simp

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
