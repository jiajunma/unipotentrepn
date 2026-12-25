import CombUnipotent.Orbit.StringSpace

/-! # A real skew shift with the prescribed primitive form -/

noncomputable section

namespace BMSZ.Orbit.StringSpace
open LinearMap Module ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : ClassicalSpace V) {n : ℕ}

def shift (n : ℕ) : Module.End ℂ (Fin (n+1) → V) where
  toFun x := Fin.lastCases (motive := fun _ ↦ V) 0 (fun i ↦ x i.succ)
  map_add' x y := by ext i; cases i using Fin.lastCases <;> simp
  map_smul' c x := by ext i; cases i using Fin.lastCases <;> simp

@[simp] theorem last (x : Fin (n+1) → V) : shift n x (Fin.last n) = 0 :=
  by simp [shift]

@[simp] theorem cast (x : Fin (n+1) → V) (i : Fin n) : shift n x i.castSucc = x i.succ :=
  by simp [shift]

theorem skew (n : ℕ) : shift n ∈ (space D n).g := by
  intro x y
  change pairing D n (shift n x) y + pairing D n x (shift n y) = 0
  rw [pairing_apply,pairing_apply,Fin.sum_univ_castSucc,Fin.sum_univ_succ
    (fun i ↦ weight i * D.B (x i) (shift n y i.rev))]
  simp only [last,Fin.rev_zero,map_zero,LinearMap.zero_apply,mul_zero,zero_add,add_zero,
    Fin.rev_succ,Fin.rev_castSucc,cast,step,neg_mul,Finset.sum_neg_distrib,add_neg_cancel]

theorem element (n : ℕ) : RealElement (space D n) (shift n) := by
  refine ⟨skew D n,fun x ↦ ?_⟩
  change real D n (shift n x) = shift n (real D n x)
  ext i
  cases i using Fin.lastCases <;> simp [real_apply]

def slot (i : Fin (n+1)) := LinearMap.single ℂ (fun _ : Fin (n+1) ↦ V) i

theorem first (x : V) : shift n (slot (0 : Fin (n+1)) x) = 0 := by
  ext i
  cases i using Fin.lastCases <;> simp [slot]

theorem lower (i : Fin n) (x : V) :
    shift n (slot i.succ x) = slot i.castSucc x := by
  ext j
  cases j using Fin.lastCases <;> simp [slot,Pi.single_apply]

theorem endpoint (x : V) (j : ℕ) (h : j ≤ n) :
    (shift n ^ j) (slot (⟨j,by omega⟩ : Fin (n+1)) x) = slot 0 x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let i : Fin n := ⟨j,h⟩
    rw [pow_succ,Module.End.mul_eq_comp,comp_apply]
    change (shift n ^ j) (shift n (slot i.succ x)) = _
    rw [lower]
    exact ih (by omega)

theorem ends (n : ℕ) (x : V) : (shift n ^ n) (slot (Fin.last n) x) = slot 0 x :=
  endpoint x n le_rfl

theorem killed (n : ℕ) (x : V) : (shift n ^ (n+1)) (slot (Fin.last n) x) = 0 := by
  rw [pow_succ',Module.End.mul_eq_comp,comp_apply,ends,first]

theorem corners (n : ℕ) (x y : V) :
    pairing D n (slot 0 x) (real D n (slot (Fin.last n) y)) =
      (-1 : ℂ)^(n/2) * D.B x (D.J y) := by
  rw [pairing_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [slot,real_apply,weight]
  intro j _ hj
  simp [slot,hj]

/-- With unit off-diagonal entries the primitive form is exactly
the original Hermitian form, without a positive scale factor. -/
theorem form (n : ℕ) (x y : V) :
    primitive (space D n) (shift n) n (slot (Fin.last n) x) (slot (Fin.last n) y) = D.H x y := by
  rw [primitive,ends,primitiveFactor]
  change ((-1 : ℂ)^(n/2) * phase (D.d * (-1)^n * (-1)^n)) *
    pairing D n (slot 0 x) (real D n (slot (Fin.last n) y)) = _
  rw [mul_assoc D.d,signs,mul_one,corners,mul_mul_mul_comm,signs,one_mul]
  rfl

end BMSZ.Orbit.StringSpace
