import CombUnipotent.Analysis.IntegralMarkOrbitHead

/-! # Primitive multiplicity spaces and graded head spaces -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable (hx : x ∈ C.p) (u : GradedHead C x n U) (ha : a*a = 1)

def topGrade (n : ℕ) (a : ℂ) := (-1:ℂ)^n * a

include ha in
theorem topGrade_sq (n : ℕ) : topGrade n a * topGrade n a = 1 := by
  rw [topGrade,mul_mul_mul_comm,neg_one_square,ha,one_mul]

include hx u in
theorem pow_bottom (v : Grade C U (topGrade n a)) :
    (x^n) v.val ∈ C.kernelEnd x n a := by
  rw [C.mem_kernelEnd]
  refine ⟨?_,?_,v.val,rfl⟩
  · rw [← mul_apply_eq_comp,← pow_succ']
    exact mem_ker.mp (u.le v.prop.1)
  rw [grade_pow hx,Module.End.mem_eigenspace_iff.mp v.prop.2,map_smul,smul_smul,
    show (-1:ℂ)^n * topGrade n a = a by rw [topGrade,← mul_assoc,neg_one_square,one_mul]]

include hx ha in
theorem top_lift (w : C.kernelEnd x n a) :
    ∃ v ∈ ker (x^(n+1)), C.S v = topGrade n a • v ∧ (x^n) v = w.val := by
  obtain ⟨hm,hg,y,hy⟩ := (C.mem_kernelEnd _ _ _ _).mp w.prop
  have hk : (x^(n+1)) y = 0 := by rw [pow_succ',mul_apply_eq_comp,hy,hm]
  have hs : (x ^ n) (C.S y) = topGrade n a • w.val := by
    rw [topGrade,mul_smul,← hg,← hy,grade_pow hx,smul_smul,neg_one_square,one_smul]
  refine ⟨(2⁻¹:ℂ) • (y + topGrade n a • C.S y),mem_ker.mpr ?_,?_,?_⟩
  · rw [map_smul,map_add,map_smul,hk,grade_lower hx hk,smul_zero,add_zero,smul_zero]
  · rw [map_smul,grade_project C (topGrade_sq ha n),smul_comm]
  rw [map_smul,map_add,map_smul,hy,hs,smul_smul,topGrade_sq ha n,one_smul,
    ← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

def GradedHead.equiv (u : GradedHead C x n U) (hx : x ∈ C.p) (ha : a*a = 1) :
    Grade C U (topGrade n a) ≃ₗ[ℂ] C.kernelEndPiece x n a := by
  let L := C.kernelEnd x n a
  let A := (C.kernelEnd x (n+1) a).comap L.subtype
  let φ := (x^n).restrict (p := U ⊓ C.S.eigenspace (topGrade n a)) (q := L)
    (fun v hv ↦ pow_bottom hx u (⟨v,hv⟩ : Grade C U (topGrade n a)))
  apply LinearEquiv.ofBijective (A.mkQ ∘ₗ φ)
  constructor
  · apply ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    have hh : (x^n) v.val ∈ C.kernelEnd x (n+1) a :=
      (Submodule.Quotient.mk_eq_zero A).mp (mem_ker.mp hv)
    exact Subtype.ext (Submodule.disjoint_def.mp u.disjoint v.val ⟨hh.1.1,hh.2⟩ v.prop.1)
  intro w
  obtain ⟨w,rfl⟩ := A.mkQ_surjective w
  obtain ⟨y,hy,hs,hz⟩ := top_lift hx ha w
  rw [← u.cover] at hy
  obtain ⟨v,hv,z,hz',rfl⟩ := Submodule.mem_sup.mp hy
  have ht : C.S z = topGrade n a • z := by
    rw [map_add,smul_add] at hs
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp u.disjoint _ _ (U.sub_mem (u.stable z hz') (U.smul_mem _ hz'))
    have he : C.S z - topGrade n a • z = topGrade n a • v - C.S v := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using hs
    rw [he]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (lower_stable hx n v hv)
  let p : Grade C U (topGrade n a) := ⟨z,hz',Module.End.mem_eigenspace_iff.mpr ht⟩
  refine ⟨p,Eq.symm ((Submodule.Quotient.eq A).mpr ?_)⟩
  have hq' : w.val - (x^n) z ∈ L := (w - φ p).prop
  change w.val - (x^n) z ∈ C.kernelEnd x (n+1) a
  refine ⟨hq'.1,?_⟩
  rw [← hz,map_add,add_sub_cancel_right]
  exact hv.2

end BMSZ.ClassicalSpace.PolarOrbit.Graded
