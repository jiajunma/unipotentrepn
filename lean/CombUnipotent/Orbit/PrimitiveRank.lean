import CombUnipotent.Orbit.InertiaMap

/-!
# The rank of a primitive form

For a real skew-adjoint map the radical on ker X^(n+1) projects by
X^n to ker X ∩ im X^(n+1). This identifies the two indices with the
multiplicity of the corresponding row length, including zero rows.
-/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

structure RealElement (C : ClassicalSpace V) (X : Module.End ℂ V) : Prop where
  skew : X ∈ C.g
  real : C.IsReal X

theorem primitiveFactor_ne (d : ℂ) (n : ℕ) : primitiveFactor d n ≠ 0 := by
  simp only [primitiveFactor,phase]
  split <;> simp

namespace RealElement

variable {C : ClassicalSpace V} {X : Module.End ℂ V} (h : RealElement C X)

def form (h : RealElement C X) (n : ℕ) : Hermitian V where
  B := primitive C X n
  add x y z := by rw [primitive,primitive,primitive,map_add,map_add,LinearMap.add_apply,mul_add]
  smul a x y := by
    rw [primitive,primitive,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]
  herm := primitive_hermitian h.skew h.real n

theorem form_apply (n : ℕ) (x y : V) :
    (h.form n).B x y = primitive C X n x y := rfl

theorem in_perp {n : ℕ} {P : Submodule ℂ V} {x : V} :
    x ∈ (h.form n).perp P ↔ ∀ y ∈ P, C.B ((X^n) x) (C.J y) = 0 := by
  change (∀ y ∈ P, primitive C X n x y = 0) ↔ _
  simp only [primitive,mul_eq_zero,primitiveFactor_ne,false_or]

theorem rad_top (n : ℕ) : (h.form n).rad ⊤ = ker (X^n) := by
  ext x
  rw [Hermitian.rad,Submodule.mem_inf,h.in_perp,mem_ker]
  constructor
  · intro he
    apply C.nondegenerate.1
    intro y
    obtain ⟨z,rfl⟩ := C.J_surjective y
    exact he.2 z trivial
  · intro he; simp [he]

include h
theorem J_pow (n : ℕ) (x : V) : (X^n) (C.J x) = C.J ((X^n) x) :=
  comm_pow (f := C.J) (fun v ↦ (h.real v).symm) n x

theorem J_mem_ker (n : ℕ) (x : V) : C.J x ∈ ker (X^n) ↔ x ∈ ker (X^n) := by
  rw [mem_ker,h.J_pow,mem_ker,← C.J_injective.eq_iff (a := (X^n) x),map_zero]

theorem ker_le_rad (n : ℕ) : ker (X^n) ≤ (h.form n).rad (ker (X^(n+1))) := by
  intro x hx
  rw [Hermitian.rad,Submodule.mem_inf,h.in_perp,mem_ker,pow_succ',Module.End.mul_eq_comp,
    comp_apply,mem_ker.mp hx]
  simp

theorem range_perp (n : ℕ) : ker (X^(n+1)) ≤ (h.form n).perp (range X) := by
  intro x hx
  apply h.in_perp.mpr
  rintro _ ⟨y,rfl⟩
  have he := h.skew ((X^n) x) (C.J y)
  rw [← mul_apply_eq_comp X (X^n),← pow_succ',mem_ker.mp hx,map_zero,LinearMap.zero_apply,zero_add] at he
  rw [h.real]; exact he

theorem shift (n : ℕ) (x y : V) : (h.form n).B (X x) (X y) = (h.form (n+2)).B x y := by
  rw [form_apply,form_apply,primitive,primitive,primitiveFactor_two,h.real,
    ← mul_apply_eq_comp (X^n) X,← pow_succ,pow_succ' X (n+1),Module.End.mul_eq_comp,comp_apply,
    eq_neg_of_add_eq_zero_left (h.skew _ _),neg_mul_neg]

variable [FiniteDimensional ℂ V]

theorem rad_iff (n : ℕ) (x : V) :
    x ∈ (h.form n).rad (ker (X^(n+1))) ↔ (X^n) x ∈ level X (n+1) := by
  rw [Hermitian.rad,Submodule.mem_inf,h.in_perp,level,Submodule.mem_inf,mem_ker,
    pow_succ' X n,Module.End.mul_eq_comp,comp_apply,mem_ker,← Module.End.mul_eq_comp]
  apply and_congr_right
  intro _
  rw [← pow_succ',← orthogonal_ker_pow h.skew,BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx z hz
    obtain ⟨y,rfl⟩ := C.J_surjective z
    exact reflexive C _ _ (hx y ((h.J_mem_ker _ _).mp hz))
  · intro hx y hy
    exact reflexive C _ _ (hx _ ((h.J_mem_ker _ _).mpr hy))

theorem map_rad (n : ℕ) :
    ((h.form n).rad (ker (X^(n+1)))).map (X^n) = level X (n+1) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact (h.rad_iff _ _).mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := image_pow_le X (Nat.le_succ n) hy.2
    exact ⟨x,(h.rad_iff _ _).mpr hy,rfl⟩

theorem dim_rad (n : ℕ) :
    finrank ℂ ((h.form n).rad (ker (X^(n+1)))) = finrank ℂ (ker (X^n)) + column X (n+1) := by
  have he := Parabolic.dim_image ((h.form n).rad (ker (X^(n+1)))) (X^n)
  rw [h.map_rad,inf_eq_left.mpr (h.ker_le_rad n),add_comm] at he
  exact he.symm

/-- Positive and negative indices of the primitive form on the kernel. -/
def pair (h : RealElement C X) (n : ℕ) : Signs := (h.form n).indices (ker (X^(n+1)))

def total (h : RealElement C X) (n : ℕ) : Signs := (h.form n).indices ⊤

theorem inertia (n : ℕ) : Inertia C X n (h.pair n) :=
  ⟨(h.form n).frame_spec 1 _,(h.form n).frame_spec (-1) _⟩

theorem total_size (n : ℕ) : (h.total n).1 + (h.total n).2 = powerRank X n := by
  have he := (h.form n).index_rank ⊤
  rw [h.rad_top,finrank_top] at he
  exact Nat.add_right_cancel (he.trans (X^n).finrank_range_add_finrank_ker.symm)

theorem pair_size (n : ℕ) :
    (h.pair n).1 + (h.pair n).2 + column X (n+1) = column X n := by
  have he := (h.form n).index_rank (ker (X^(n+1)))
  rw [h.dim_rad] at he
  have h₁ := (X^n).finrank_range_add_finrank_ker
  have h₂ := (X^(n+1)).finrank_range_add_finrank_ker
  have hr := rank_step X n
  unfold powerRank at hr
  simp only [pair,Hermitian.indices]
  omega

/-- On im X the form of degree n pulls back to the full form of degree n+2. -/
theorem indices_range (n : ℕ) : (h.form n).indices (range X) = h.total (n+2) := by
  have he (v : V) : (h.form (n+2)).val v = (h.form n).val (X v) :=
    congrArg Complex.re (h.shift n v v).symm
  exact Prod.ext (Hermitian.pullback 1 X he).symm (Hermitian.pullback (-1) X he).symm

theorem total_step (n : ℕ) :
    h.total n = h.pair n + h.total (n+2) + SYD.eqPair (column X (n+1)) := by
  rw [← h.indices_range,total,pair]
  apply Hermitian.orthogonal_indices (h.range_perp n) le_top le_top
  · rw [h.rad_top]; exact h.dim_rad n
  · have ht := (h.form n).index_rank (range X)
    have hi := h.indices_range n
    have hr := h.total_size (n+2)
    rw [← hi,Hermitian.indices] at hr
    have he := rank_step X (n+1)
    change powerRank X (n+1) = column X (n+1) + powerRank X (n+2) at he
    have ha := (X^(n+1)).finrank_range_add_finrank_ker
    rw [h.dim_rad,h.rad_top,finrank_top]
    simp only [powerRank] at hr he
    omega

end RealElement
end BMSZ.Orbit
