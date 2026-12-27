import CombUnipotent.Analysis.IntegralPolarVariable

/-! # Polynomial multiplication on the point fibre of the joint tensor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

variable {R W : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup W] [Module ℂ W]
  [Algebra R (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass R (Poly W) (MvPolynomial ι ℂ)] [SMulCommClass R ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ R (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [Module R M] [IsScalarTower ℂ R M] {x : Module.End ℂ W}

open TensorProduct

def purePair (R : Type*) [CommRing R] [Algebra ℂ R]
    [Algebra R (MvPolynomial ι ℂ)] [SMulCommClass R (Poly W) (MvPolynomial ι ℂ)]
    [SMulCommClass R ℂ (MvPolynomial ι ℂ)] [IsScalarTower ℂ R (MvPolynomial ι ℂ)]
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
    (x : Module.End ℂ W) : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] tensorFibre x R (MvPolynomial ι ℂ) M :=
  LinearMap.mk₂ ℂ (fun p m ↦ (multiple _ (point x).asIdeal).mkQ (p ⊗ₜ[R] m))
    (by intros; rw [add_tmul,map_add])
    (by intros; rw [← smul_tmul',LinearMap.map_smul_of_tower])
    (by intros; rw [tmul_add,map_add])
    (by intros; rw [← smul_tmul,← smul_tmul',LinearMap.map_smul_of_tower])

theorem purePair_apply (p : MvPolynomial ι ℂ) (m : M) :
    purePair R M x p m = (multiple _ (point x).asIdeal).mkQ (p ⊗ₜ[R] m) := rfl

theorem presents_all (v : tensorFibre x R (MvPolynomial ι ℂ) M) :
    ∃ F, Presents (purePair R M x) F v := by
  obtain ⟨v,rfl⟩ := (multiple _ _).mkQ_surjective v
  induction v using TensorProduct.inductionOn with
  | tmul p m => exact ⟨_,.pure p m⟩
  | add _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    rw [map_add]
    exact ⟨_,ha.add hb⟩

theorem purePair_balanced : Balanced (ι := ι) (purePair R M x) := by
  intro p
  let L := (LinearMap.mulLeft R p).rTensor M
  have he (s : Poly W) (v : MvPolynomial ι ℂ ⊗[R] M) : L (s • v) = s • L v := by
    induction v using TensorProduct.inductionOn with
    | tmul q m =>
      rw [smul_tmul',LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,smul_tmul']
      exact congrArg (fun r ↦ r ⊗ₜ[R] m) (Algebra.mul_smul_comm s p q)
    | add _ _ a b => rw [smul_add,map_add,a,b,map_add,smul_add]
  have hs : Stable (fun _ : Unit ↦ L.toAddMonoidHom)
      (multiple (MvPolynomial ι ℂ ⊗[R] M) (point x).asIdeal) := by
    intro _ v hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro s h w _
      change L (s • w) ∈ _
      rw [he]
      exact Submodule.smul_mem_smul h Submodule.mem_top
    intro v w hv hw
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  exact ⟨hs.modulo (),fun _ _ ↦ rfl⟩

theorem purePair_vanish {I : Ideal R}
    (hi : I ≤ Module.annihilator R M)
    (p : MvPolynomial ι ℂ) (hp : p ∈ I.map (algebraMap R _) ⊔
      (point x).asIdeal.map (algebraMap (Poly W) _)) (m : M) : purePair R M x p m = 0 := by
  obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hp
  have hr' : r ∈ multiple (MvPolynomial ι ℂ) I := by rw [multiple,Ideal.smul_top_eq_map]; exact hr
  have hs' : s ∈ multiple (MvPolynomial ι ℂ) (point x).asIdeal := by
    rw [multiple,Ideal.smul_top_eq_map]; exact hs
  rw [map_add,LinearMap.add_apply,purePair_apply,purePair_apply]
  have hz : r ⊗ₜ[R] m = 0 := by
    refine Submodule.smul_induction_on (p := fun z : MvPolynomial ι ℂ ↦ z ⊗ₜ[R] m = 0) hr' ?_ ?_
    · intro p hp w _
      rw [smul_tmul,Module.mem_annihilator.mp (hi hp),tmul_zero]
    intro p q h g
    rw [add_tmul,h,g,add_zero]
  rw [hz,map_zero,zero_add,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine Submodule.smul_induction_on
    (p := fun z : MvPolynomial ι ℂ ↦ z ⊗ₜ[R] m ∈ multiple _ (point x).asIdeal) hs' ?_ ?_
  · intro p hp w _
    rw [← smul_tmul']
    exact Submodule.smul_mem_smul hp Submodule.mem_top
  intro p q h g
  rw [add_tmul]
  exact Submodule.add_mem _ h g

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
