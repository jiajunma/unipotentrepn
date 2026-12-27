import CombUnipotent.Analysis.IntegralFibreProject

/-! # Evaluating the joint tensor at a point over the two moment maps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module TensorProduct
open scoped Classical TensorProduct

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A M : Type*} [AddCommGroup A] [Module ℂ A] [Module (Poly V) A] [Module (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A]
  [AddCommGroup M] [Module (Poly V) M]
  {a : G → A → A} {u : G → M →+ M} {x : Module.End ℂ W}

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [IsScalarTower ℂ (Poly V) A]
  {y : Module.End ℂ V} {φ : A →ₗ[ℂ] ℂ}

/-- Evaluation at a joint point with specified left and right images. -/
structure Above (φ : A →ₗ[ℂ] ℂ) (x : Module.End ℂ W) (y : Module.End ℂ V) : Prop where
  source : ∀ (f : Poly V) z, φ (f • z) = ev y f * φ z
  target : ∀ (f : Poly W) z, φ (f • z) = ev x f * φ z

namespace Above

variable (h : Above φ x y)

def tensor (h : Above φ x y) : A ⊗[Poly V] M →ₗ[Poly V] Fibre M y :=
  TensorProduct.lift {
    toFun := fun z ↦ φ z • (multiple M (point y).asIdeal).mkQ
    map_add' := fun z w ↦ by rw [map_add,add_smul]
    map_smul' := fun f z ↦ by
      ext m
      simp only [h.source,LinearMap.smul_apply,RingHom.id_apply]
      rw [scalar_fibre,mul_smul] }

omit [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A] [IsScalarTower ℂ (Poly V) A] in
theorem tensor_tmul (z : A) (m : M) :
    h.tensor (z ⊗ₜ[Poly V] m) = φ z • (multiple M (point y).asIdeal).mkQ m := rfl

omit [SMulCommClass (Poly V) ℂ A] [IsScalarTower ℂ (Poly W) A] [IsScalarTower ℂ (Poly V) A] in
theorem kills_smul (f : Poly W) (hf : f ∈ (point x).asIdeal) (t : A ⊗[Poly V] M) :
    h.tensor (f • t) = 0 := by
  have hv : ev x f = 0 := RingHom.mem_ker.mp hf
  induction t using TensorProduct.inductionOn with
  | tmul z m => rw [smul_tmul',tensor_tmul,h.target,hv,zero_mul,zero_smul]
  | add v w hv hw => rw [smul_add,map_add,hv,hw,add_zero]

theorem kills : (multiple (A ⊗[Poly V] M) (point x).asIdeal).restrictScalars ℂ ≤
    ((h.tensor (M := M)).restrictScalars ℂ).ker := by
  intro z hz
  change h.tensor z = 0
  exact Submodule.smul_induction_on (p := fun t : A ⊗[Poly V] M ↦ h.tensor t = 0)
    (I := (point x).asIdeal) (N := (⊤ : Submodule (Poly W) (A ⊗[Poly V] M))) hz
    (fun f hf t _ ↦ h.kills_smul f hf t) (fun v w hv hw ↦ by rw [map_add,hv,hw,add_zero])

def evaluate (h : Above φ x y) : tensorFibre x (Poly V) A M →ₗ[ℂ] Fibre M y :=
  ((multiple _ (point x).asIdeal).restrictScalars ℂ).liftQ (h.tensor.restrictScalars ℂ) h.kills

theorem evaluate_mk (z : A) (m : M) :
    h.evaluate ((multiple _ (point x).asIdeal).mkQ (z ⊗ₜ[Poly V] m)) =
      φ z • (multiple M (point y).asIdeal).mkQ m := rfl

theorem onto (h1 : ∃ z, φ z = 1) : Function.Surjective (h.evaluate (M := M)) := by
  obtain ⟨z,hz⟩ := h1
  intro v
  obtain ⟨m,rfl⟩ := (multiple _ _).mkQ_surjective v
  exact ⟨(multiple _ _).mkQ (z ⊗ₜ[Poly V] m),by rw [h.evaluate_mk,hz,one_smul]⟩

end Above

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
