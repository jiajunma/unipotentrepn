import CombUnipotent.Orbit.StringComparison

/-! # Real classical space of a Jordan string with a multiplicity space

Use divided powers for the string basis, so that the raising operator
has unit entries. The sign at the two ends is fixed by (9.1).
-/

noncomputable section

namespace BMSZ.Orbit.StringSpace
open LinearMap Module ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : ClassicalSpace V) {n : ℕ}

def weight (i : Fin (n+1)) : ℂ := (-1 : ℂ)^(n/2) * (-1)^i.val

theorem signs (n : ℕ) : (-1 : ℂ)^n * (-1)^n = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem sq (i : Fin (n+1)) : weight i * weight i = 1 := by
  rw [weight,mul_mul_mul_comm,signs,signs,one_mul]

theorem prod (i : Fin (n+1)) : weight i * weight i.rev = (-1)^n := by
  rw [weight,weight,mul_mul_mul_comm,signs,one_mul,← pow_add,Fin.val_rev,
    show i.val + (n+1-(i.val+1)) = n by omega]

theorem reverse (i : Fin (n+1)) : weight i.rev = (-1)^n * weight i := by
  rw [← prod i,mul_comm (weight i) _,mul_assoc,sq,mul_one]

theorem step (i : Fin n) : weight i.succ = -weight i.castSucc := by
  simp [weight,pow_succ]

theorem sum_rev (f : Fin (n+1) → ℂ) : ∑ i : Fin (n+1), f i.rev = ∑ i, f i :=
  Equiv.sum_comp (⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ : Fin (n+1) ≃ Fin (n+1)) f

def pairing (n : ℕ) : LinearMap.BilinForm ℂ (Fin (n+1) → V) :=
  LinearMap.mk₂ ℂ (fun (x y : Fin (n+1) → V) ↦ ∑ i, weight i * D.B (x i) (y i.rev))
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm])

theorem pairing_apply (x y : Fin (n+1) → V) :
    pairing D n x y = ∑ i, weight i * D.B (x i) (y i.rev) := rfl

def real (n : ℕ) : (Fin (n+1) → V) →ₗ⋆[ℂ] (Fin (n+1) → V) where
  toFun x i := D.J (x i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c _ := funext fun _ ↦ map_smulₛₗ _ c _

def cartan (n : ℕ) : Module.End ℂ (Fin (n+1) → V) where
  toFun x i := weight i • D.L (x i.rev)
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' c _ := by ext; simp [smul_comm c]

theorem real_apply (x : Fin (n+1) → V) (i) : real D n x i = D.J (x i) := rfl

theorem cartan_apply (x : Fin (n+1) → V) (i) :
    cartan D n x i = weight i • D.L (x i.rev) := rfl

theorem positive_sum {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] (A : ∀ i, ClassicalSpace (M i)) (x : ∀ i, M i) (hx : x ≠ 0) :
    0 < (∑ i, (A i).B ((A i).L (x i)) ((A i).J (x i))).re := by
  rw [Complex.re_sum]
  apply Finset.sum_pos'
  · intro i _
    by_cases h : x i = 0
    · simp [h]
    exact le_of_lt ((A i).pos _ h)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,Finset.mem_univ _,(A i).pos _ hi⟩

def space (n : ℕ) : ClassicalSpace (Fin (n+1) → V) where
  ε := D.ε * (-1)^n
  d := D.d * (-1)^n
  ε_sq := by rw [mul_mul_mul_comm,D.ε_sq,signs,one_mul]
  d_sq := by rw [mul_mul_mul_comm,D.d_sq,signs,one_mul]
  B := pairing D n
  J := real D n
  L := cartan D n
  B_swap x y := by
    rw [pairing_apply,pairing_apply,← sum_rev (fun i ↦ weight i * D.B (y i) (x i.rev)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.rev_rev,reverse,D.B_swap (x i) (y i.rev)]
    ring
  J_sq x := by
    ext i
    rw [real_apply,real_apply,D.J_sq,mul_mul_mul_comm,signs,mul_one,Pi.smul_apply]
  L_sq x := by
    ext i
    rw [cartan_apply,cartan_apply,Fin.rev_rev,map_smul,D.L_sq,smul_smul,prod,
      smul_smul,mul_comm,Pi.smul_apply]
  B_J x y := by
    simp [pairing_apply,real_apply,D.B_J,map_sum,weight]
  B_L x y := by
    rw [pairing_apply,pairing_apply,← sum_rev (fun i ↦ weight i * D.B (x i) (y i.rev))]
    apply Finset.sum_congr rfl
    intro i _
    rw [cartan_apply,cartan_apply,Fin.rev_rev,map_smul D.B,LinearMap.smul_apply,
      map_smul,D.B_L,smul_eq_mul,smul_eq_mul,← mul_assoc,sq,one_mul]
  comm x := by
    ext i
    simp [real_apply,cartan_apply,map_smulₛₗ,D.comm,weight]
  pos x hx := by
    rw [pairing_apply]
    simp only [cartan_apply,real_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      ← mul_assoc,sq,one_mul]
    rw [sum_rev (fun i ↦ D.B (D.L (x i)) (D.J (x i)))]
    exact positive_sum (fun _ ↦ D) x hx

end BMSZ.Orbit.StringSpace
