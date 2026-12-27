import CombUnipotent.Analysis.PrincipalModel

/-!
# Restriction and extension for the spherical principal series

The compact action is the restriction of right translation on induced
sections. We allow any real inducing exponent, including both dual ones.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Frame
open MeasureTheory Real

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  (D : Frame B K) (M : Subgroup K)

/-- The two geometric properties of the compact part of the Levi. -/
structure Levi : Prop where
  normalizes : ∀ m : M, ∀ b : B, ∃ c : B, (m.val : G) * b = c * (m.val : G)
  stabilizes : ∀ m : M, ∃ q : Quat, D.act (m.val : G) (first e) = first q

variable {D M}

theorem Levi.commutes (L : D.Levi M) (m : M) (b : B) :
    ∃ c : B, (m.val : G) * b = c * (m.val : G) ∧ D.u c = D.u b := by
  obtain ⟨c,h⟩ := L.normalizes m b
  obtain ⟨q,hq⟩ := L.stabilizes m
  have hu : size q = 1 := by
    rw [← energy_first,← hq,D.compact,energy_first,size_e]
  have hv := congrArg (fun x ↦ energy (D.act x (first e))) h
  simp only [map_mul,mul_apply_eq_comp,hq,D.compact,D.line,energy_first,size_smul,
    size_e,hu,mul_one] at hv
  refine ⟨c,h,exp_injective (le_antisymm ?_ ?_)⟩
  · exact le_of_sq_le_sq hv.ge (exp_pos _).le
  · exact le_of_sq_le_sq hv.le (exp_pos _).le

variable (D M)

/-- Left M-invariants inside the continuous compact picture. -/
def sections : Submodule ℂ C(K, ℂ) where
  carrier := {f | ∀ (m : M) (k : K), f (m.val*k) = f k}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro f g hf hg m k
    simp only [add_apply,hf m k,hg m k]
  smul_mem' := by
    intro a f hf m k
    simp only [smul_apply,hf m k]

theorem one_mem : (1 : C(K,ℂ)) ∈ sections M := fun _ _ ↦ rfl

def extend (d : ℝ) (f : C(K,ℂ)) (x : G) : ℂ :=
  (exp (d * D.height x) : ℂ) * f (D.κ x)

def Induced (d : ℝ) (F : G → ℂ) : Prop :=
  ∀ (m : M) (b : B) (x : G), F ((m.val : G) * b * x) = (exp (d * D.u b) : ℂ) * F x

theorem on_K (d : ℝ) (f : C(K,ℂ)) (k : K) : D.extend d f k = f k := by
  have h : D.κ k = k := by simpa using D.read_κ 1 k
  simp only [extend, D.height_K,h,mul_zero,exp_zero,Complex.ofReal_one,one_mul]

theorem left_B (d : ℝ) (f : C(K,ℂ)) (b : B) (x : G) :
    D.extend d f (b*x) = (exp (d*D.u b) : ℂ) * D.extend d f x := by
  rw [extend,extend,height,D.left_β,D.left_κ,D.u_mul,mul_add,exp_add,
    Complex.ofReal_mul,mul_assoc]
  rfl

variable {D M}

theorem Levi.left_M (L : D.Levi M) {f : C(K,ℂ)} (hf : f ∈ sections M)
    (d : ℝ) (m : M) (x : G) : D.extend d f ((m.val : G)*x) = D.extend d f x := by
  obtain ⟨c,h,hc⟩ := L.commutes m (D.β x)
  calc
    _ = D.extend d f ((c : G) * ((m.val * D.κ x : K) : G)) := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← h, mul_assoc, D.reconstruct]
    _ = _ := by rw [D.left_B,D.on_K,hf m,hc]; rfl

theorem Levi.induced (L : D.Levi M) {f : C(K,ℂ)} (hf : f ∈ sections M)
    (d : ℝ) : D.Induced M d (D.extend d f) := by
  intro m b x
  rw [mul_assoc,L.left_M hf,D.left_B]

variable (D M) [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem restrict {d : ℝ} {F : G → ℂ} (hc : Continuous F) (h : D.Induced M d F) :
    ∃ f ∈ sections M, D.extend d f = F := by
  let f : C(K,ℂ) := ⟨fun k ↦ F k, hc.comp continuous_subtypeVal⟩
  refine ⟨f,?_,?_⟩
  · intro m k
    change F ((m.val : G) * k) = F k
    simpa [D.u_one] using h m 1 k
  · funext x
    change (exp (d*D.u (D.β x)) : ℂ) * F (D.κ x) = F x
    simpa only [Subgroup.coe_one,one_mul,D.reconstruct] using (h 1 (D.β x) (D.κ x)).symm

theorem continuous_extend (d : ℝ) (f : C(K,ℂ)) : Continuous (D.extend d f) :=
  (Real.continuous_exp.comp (continuous_const.mul D.cont_height)).ofReal.mul (f.continuous.comp D.cont_κ)

def translate (d : ℝ) (g : G) (f : C(K,ℂ)) : C(K,ℂ) :=
  ⟨fun k ↦ D.extend d f (k*g),
    (D.continuous_extend d f).comp (continuous_subtypeVal.mul continuous_const)⟩

theorem continuous_translate (d : ℝ) (f : C(K,ℂ)) :
    Continuous (fun g ↦ D.translate d g f) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((D.continuous_extend d f).comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst))

theorem translate_mem (L : D.Levi M) {f : C(K,ℂ)} (hf : f ∈ sections M) (d : ℝ) (g : G) :
    D.translate d g f ∈ sections M := by
  intro m k
  change D.extend d f ((m.val : G)*k*g) = D.extend d f (k*g)
  rw [mul_assoc,L.left_M hf]

theorem extend_translate (d : ℝ) (g : G) (f : C(K,ℂ)) (x : G) :
    D.extend d (D.translate d g f) x = D.extend d f (x*g) := by
  change _ * D.extend d f ((D.κ x : G) * g) = _
  rw [extend,extend,D.height_mul x g,D.κ_mul x g,mul_add,exp_add,Complex.ofReal_mul,mul_assoc]

theorem translate_one (d : ℝ) (f : C(K,ℂ)) : D.translate d 1 f = f := by
  ext k
  change D.extend d f (k*1) = f k
  rw [mul_one,D.on_K]

theorem translate_mul (d : ℝ) (g h : G) (f : C(K,ℂ)) :
    D.translate d (g*h) f = D.translate d g (D.translate d h f) := by
  ext k
  change D.extend d f (k*(g*h)) = D.extend d (D.translate d h f) (k*g)
  rw [D.extend_translate, mul_assoc]

def action (d : ℝ) (g : G) : C(K,ℂ) ≃ₗ[ℂ] C(K,ℂ) where
  toFun := D.translate d g
  invFun := D.translate d g⁻¹
  left_inv f := by rw [← D.translate_mul,inv_mul_cancel,D.translate_one]
  right_inv f := by rw [← D.translate_mul,mul_inv_cancel,D.translate_one]
  map_add' f h := by ext k; simp [translate,extend,mul_add]
  map_smul' a f := by ext k; simp [translate,extend,mul_left_comm]

end BMSZ.Analysis.Principal.Model.Frame
