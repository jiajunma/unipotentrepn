import CombUnipotent.Analysis.CartanJacobianSectionWeights

/-!
# Simultaneous Cartan axes in a classical space
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open RootDensity Real ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- One regular Gram square root with its ordered spectrum. -/
structure Seed (C : ClassicalSpace V) (R : Signature) where
  a : C.realGroup
  D : PositiveDiagonal a (Module.finrank ℂ V)
  inv : C.inverter * a * C.inverter⁻¹ = a⁻¹
  t : Coord R.rank
  regular : t ∉ walls R
  spectrum : Weights.Spectrum R.copies R.zeroWeights t D.d

namespace Seed
variable {C : ClassicalSpace V} {R : Signature} (H : Seed C R)
  {G : Type*} [Group G] [TopologicalSpace G]

theorem exists_of_coord (M : C.MatrixModel G) (h : R.Fits C) (g : G)
    (hr : M.coord R h g ∉ walls R) : Nonempty (Seed C R) := by
  obtain ⟨k,b,hg,_,hi,hd,_⟩ := M.radial g
  obtain ⟨D⟩ := hd 1
  have hb : C.inverter * M.rep (b 1) * C.inverter⁻¹ = (M.rep (b 1))⁻¹ := by
    rw [← M.rep_L, ← map_inv, ← map_mul, ← map_mul, hi, map_inv]
  obtain ⟨t,ht,h₀,⟨s⟩⟩ := D.ordered hb R h
  have hs : M.Singular R g t := by
    refine ⟨_,D,?_,⟨s⟩⟩
    rw [hg,map_mul,polarGram_of_compact ((M.mem_compact k).mp k.property) hb]
  have he := hs.ordered_eq ht h₀ h
  exact ⟨_,D,hb,t,he.symm ▸ hr,s⟩

def weight (u : Coord R.rank) (i : Fin (Module.finrank ℂ V)) :=
  exp (Weights.axis u (H.spectrum.enum i))

def scale (u : Coord R.rank) : Module.End ℂ V :=
  H.D.b.constr ℂ (fun i ↦ (H.weight u i : ℂ) • H.D.b i)

omit [FiniteDimensional ℂ V]
theorem scale_basis (u : Coord R.rank) (i) :
    H.scale u (H.D.b i) = (H.weight u i : ℂ) • H.D.b i := by simp [scale]

theorem scale_zero : H.scale 0 = 1 := by
  apply H.D.b.ext
  intro i
  rw [H.scale_basis,weight]
  rcases H.spectrum.enum i with ⟨j,k,(_|_)⟩ | j <;> simp [Weights.axis,Weights.pm]

theorem scale_add (u v : Coord R.rank) : H.scale (u+v) = H.scale u * H.scale v := by
  apply H.D.b.ext
  intro i
  rw [mul_apply_eq_comp,H.scale_basis,H.scale_basis,map_smul,H.scale_basis,smul_smul]
  simp only [weight,axis_add,Real.exp_add,Complex.ofReal_mul,mul_comm]

theorem scale_eigen (u : Coord R.rank) (a : Slots R) {x : V}
    (hx : H.a.val x = (exp (Weights.axis H.t a) : ℂ) • x) :
    H.scale u x = (exp (Weights.axis u a) : ℂ) • x := by
  refine transport_eigen H.D.b H.a.val.toLinearMap (H.scale u) (fun i ↦ (H.D.d i : ℂ))
    (fun i ↦ (H.weight u i : ℂ)) H.D.eigen (H.scale_basis u) ?_ hx
  intro i hi
  rw [H.spectrum.value] at hi
  rw [axis_eq H.regular (Real.exp_injective (Complex.ofReal_injective hi)) u]
  rfl

theorem scale_real (u : Coord R.rank) (x : V) :
    C.J (H.scale u x) = H.scale u (C.J x) := by
  suffices C.J.comp (H.scale u) = (H.scale u).comp C.J from DFunLike.congr_fun this x
  apply H.D.b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,H.scale_basis,map_smulₛₗ,
    Complex.conj_ofReal,H.scale_eigen u (H.spectrum.enum i)]
  · rfl
  · rw [← H.a.property.2,H.D.eigen,map_smulₛₗ,Complex.conj_ofReal,H.spectrum.value]

theorem scale_isometry (u : Coord R.rank) (x y : V) :
    C.B (H.scale u x) (H.scale u y) = C.B x y := by
  suffices C.B.compl₁₂ (H.scale u) (H.scale u) = C.B from
    DFunLike.congr_fun (DFunLike.congr_fun this x) y
  apply H.D.b.ext
  intro i
  apply H.D.b.ext
  intro j
  change C.B (H.scale u (H.D.b i)) (H.scale u (H.D.b j)) = C.B (H.D.b i) (H.D.b j)
  rw [H.scale_basis,H.scale_basis]
  have he := H.a.property.1 (H.D.b i) (H.D.b j)
  rw [H.D.eigen,H.D.eigen] at he
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at he ⊢
  by_cases h : C.B (H.D.b i) (H.D.b j) = 0
  · rw [h,mul_zero]
  have h' := mul_right_cancel₀ h (he.trans (one_mul _).symm)
  rw [H.spectrum.value,H.spectrum.value,← Complex.ofReal_mul,← Real.exp_add,
    ← Complex.ofReal_one,← Real.exp_zero] at h'
  have heq := eq_neg_of_add_eq_zero_left (Real.exp_injective (Complex.ofReal_injective h'))
  rw [← axis_opposite] at heq
  have hu := axis_eq H.regular heq u
  rw [axis_opposite] at hu
  rw [weight,weight,← Complex.ofReal_mul,← Real.exp_add,hu,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_mul]

def axis (u : Coord R.rank) : C.realGroup :=
  ⟨{ H.scale u with
       invFun := H.scale (-u)
       left_inv := fun x ↦ by
         change H.scale (-u) (H.scale u x) = x
         rw [← mul_apply_eq_comp,← H.scale_add,neg_add_cancel,H.scale_zero]
         rfl
       right_inv := fun x ↦ by
         change H.scale u (H.scale (-u) x) = x
         rw [← mul_apply_eq_comp,← H.scale_add,add_neg_cancel,H.scale_zero]
         rfl },
   H.scale_isometry u,H.scale_real u⟩

theorem axis_inv (u : Coord R.rank) :
    C.inverter * H.axis u * C.inverter⁻¹ = (H.axis u)⁻¹ := by
  have h := H.inv
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at h
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply H.D.b.ext
  intro i
  change C.L (H.scale u (H.D.b i)) = H.scale (-u) (C.L (H.D.b i))
  have hi : H.a.val (C.L (H.D.b i)) = (((H.D.d i)⁻¹ : ℝ) : ℂ) • C.L (H.D.b i) := by
    have he := congrArg (fun v : C.realGroup ↦ v.val (H.D.b i)) h
    change H.a.val (C.L (H.a.val (H.D.b i))) = C.L (H.D.b i) at he
    rw [H.D.eigen,map_smul,map_smul] at he
    rw [Complex.ofReal_inv]
    exact (eq_inv_smul_iff₀ (by exact_mod_cast (H.D.pos i).ne')).mpr he
  rw [H.spectrum.value,← Real.exp_neg,← axis_opposite] at hi
  rw [H.scale_basis,map_smul,H.scale_eigen (-u) (opposite (R := R) (H.spectrum.enum i)) hi,
    axis_opposite,axis_neg,neg_neg]
  rfl

end Seed
end BMSZ.Analysis.Polar
