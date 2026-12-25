import CombUnipotent.Orbit.StringSpace

/-! # Orthogonal sums of classical spaces of common type -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  {C : ClassicalSpace V}

/-- Fix both signs also for an empty sum. -/
structure OrthogonalFamily (C : ClassicalSpace V) (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] where
  D : ∀ i, ClassicalSpace (M i)
  ε : ∀ i, (D i).ε = C.ε
  d : ∀ i, (D i).d = C.d

namespace OrthogonalFamily
variable (A : OrthogonalFamily C M)

def pairing : LinearMap.BilinForm ℂ (∀ i, M i) :=
  LinearMap.mk₂ ℂ (fun (x y : ∀ i, M i) ↦ ∑ i, (A.D i).B (x i) (y i))
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])

def real : (∀ i, M i) →ₗ⋆[ℂ] (∀ i, M i) where
  toFun x i := (A.D i).J (x i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c _ := funext fun _ ↦ map_smulₛₗ _ c _

def cartan : Module.End ℂ (∀ i, M i) where
  toFun x i := (A.D i).L (x i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c _ := funext fun _ ↦ map_smul _ c _

theorem pairing_apply (x y : ∀ i, M i) : A.pairing x y = ∑ i, (A.D i).B (x i) (y i) := rfl

def space : ClassicalSpace (∀ i, M i) where
  ε := C.ε
  d := C.d
  ε_sq := C.ε_sq
  d_sq := C.d_sq
  B := A.pairing
  J := A.real
  L := A.cartan
  B_swap x y := by
    rw [pairing_apply,pairing_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(A.D i).B_swap,A.ε]
  J_sq x := by
    ext i
    change (A.D i).J ((A.D i).J (x i)) = (C.ε*C.d) • x i
    rw [(A.D i).J_sq,A.ε,A.d]
  L_sq x := by
    ext i
    change (A.D i).L ((A.D i).L (x i)) = C.d • x i
    rw [(A.D i).L_sq,A.d]
  B_J x y := by
    rw [pairing_apply,pairing_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (A.D i).B_J _ _
  B_L x y := by
    rw [pairing_apply,pairing_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (A.D i).B_L _ _
  comm x := funext fun i ↦ (A.D i).comm _
  pos := StringSpace.positive_sum A.D

theorem form (x y : ∀ i, M i) : A.space.B x y = ∑ i, (A.D i).B (x i) (y i) := rfl

theorem j (x : ∀ i, M i) (i : ι) : A.space.J x i = (A.D i).J (x i) := rfl

def sumMap (X : ∀ i, Module.End ℂ (M i)) : Module.End ℂ (∀ i, M i) where
  toFun x i := X i (x i)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c _ := funext fun _ ↦ map_smul _ c _

variable {X : ∀ i, Module.End ℂ (M i)}

omit [Fintype ι] in
theorem sum_apply (x : ∀ i, M i) (i : ι) : sumMap X x i = X i (x i) := rfl

theorem element (he : ∀ i, RealElement (A.D i) (X i)) : RealElement A.space (sumMap X) := by
  constructor
  · intro x y
    rw [form,form,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ (he i).skew _ _
  · exact fun _ ↦ funext fun i ↦ (he i).real _

variable [DecidableEq ι]

omit [Fintype ι] in
theorem sum_single (i : ι) (x : M i) :
    sumMap X (Pi.single i x) = Pi.single i (X i x) := by
  ext j
  by_cases h : j = i
  · subst j; simp [sum_apply]
  simp [sum_apply,Pi.single_eq_of_ne h]

omit [Fintype ι] in
theorem pow_single (i : ι) (n : ℕ) (x : M i) :
    (sumMap X ^ n) (Pi.single i x) = Pi.single i ((X i ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_eq_comp,Module.End.mul_eq_comp,
      comp_apply,comp_apply,ih,sum_single]

theorem primitive_single (i : ι) (n : ℕ) (x y : M i) :
    primitive A.space (sumMap X) n (Pi.single i x) (Pi.single i y) =
    primitive (A.D i) (X i) n x y := by
  rw [primitive,primitive,pow_single,form,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [j,Pi.single_eq_same,Pi.single_eq_same,A.d]; rfl
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,map_zero,LinearMap.zero_apply]

end OrthogonalFamily
end BMSZ.Orbit
