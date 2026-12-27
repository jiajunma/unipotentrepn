import CombUnipotent.Analysis.IntegralFibreEmpty

/-! # The target stabilizer acts on both fibres -/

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

variable {H K : Type*} {b : TargetMove (Poly V) (Poly W) H a}

def Fixes (b : TargetMove (Poly V) (Poly W) H a) (i : K → H) (x : Module.End ℂ W) : Prop :=
  ∀ k f, f ∈ (point x).asIdeal → ∃ g ∈ (point x).asIdeal,
    ∀ z : A, b.move (i k) (f • z) = g • b.move (i k) z

namespace Fixes
variable {i : K → H} (h : Fixes b i x)

omit [Group G] [Module ℂ A] [SMulCommClass (Poly V) ℂ A] [IsScalarTower ℂ (Poly W) A] in
include h in
theorem tensor (M : Type*) [AddCommGroup M] [Module (Poly V) M] :
    Stable (fun k ↦ b.tensor M (i k)) (multiple (A ⊗[Poly V] M) (point x).asIdeal) := by
  intro k z hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro f hf t ht
    clear ht
    obtain ⟨g,hg,he⟩ := h k f hf
    have hs : b.tensor M (i k) (f • t) = g • b.tensor M (i k) t := by
      induction t using TensorProduct.inductionOn with
      | tmul z y =>
        rw [smul_tmul',TargetMove.tensor_tmul,he,TargetMove.tensor_tmul,smul_tmul']
      | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]
    rw [hs]
    exact Submodule.smul_mem_smul hg Submodule.mem_top
  · intro z t hz ht
    rw [map_add]
    exact Submodule.add_mem _ hz ht

omit [Group G] [Module ℂ A] [SMulCommClass (Poly V) ℂ A] [IsScalarTower ℂ (Poly W) A] in
include h in
theorem theta (u : G → M →+ M) :
    Stable (fun k ↦ b.action u (i k)) (multiple (Theta (Poly V) (Poly W) a u) (point x).asIdeal) := by
  intro k z hz
  rw [← map_multiple] at hz ⊢
  obtain ⟨z,hz,rfl⟩ := hz
  exact ⟨_,h.tensor M k _ hz,rfl⟩

def target (h : Fixes b i x) (u : G → M →+ M) (k : K) :
    Fibre (Theta (Poly V) (Poly W) a u) x → Fibre (Theta (Poly V) (Poly W) a u) x :=
  (h.theta u).modulo k

variable [IsScalarTower ℂ (Poly V) A]

def joint (h : Fixes b i x) (M : Type*) [AddCommGroup M] [Module (Poly V) M] (k : K) :
    Module.End ℂ (tensorFibre x (Poly V) A M) where
  toFun := (h.tensor M).modulo k
  map_add' := map_add _
  map_smul' c z := by
    obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective z
    change (h.tensor M).modulo k
      (c • (multiple (A ⊗[Poly V] M) (point x).asIdeal).mkQ z) =
      c • (h.tensor M).modulo k ((multiple _ _).mkQ z)
    rw [← LinearMap.map_smul_of_tower,Stable.modulo_mk,Stable.modulo_mk]
    have hs : b.tensor M (i k) (c • z) = c • b.tensor M (i k) z :=
      LinearMap.map_smul_of_tower ((b.move (i k)).rTensor M) c z
    rw [hs,LinearMap.map_smul_of_tower]

omit [Group G] in
theorem project_target (k : K) (z : tensorFibre x (Poly V) A M) :
    h.target u k (project a u x z) = project a u x (h.joint M k z) := by
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective z
  rfl

omit [Group G] in
theorem joint_tmul (k : K) (z : A) (m : M) :
    h.joint M k ((multiple _ _).mkQ (z ⊗ₜ[Poly V] m)) =
      (multiple _ _).mkQ (b.move (i k) z ⊗ₜ[Poly V] m) := rfl

theorem joint_commute {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M)}
    (hp : PureAction a u x ρ) (k : K) (g : G) (z : tensorFibre x (Poly V) A M) :
    h.joint M k (ρ g z) = ρ g (h.joint M k z) := by
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul z y => rw [hp g,joint_tmul,joint_tmul,hp g,b.commute]
  | add v w hv hw => simp only [map_add,hv,hw]

end Fixes

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
