import CombUnipotent.Analysis.IntegralFibreStabilizer

/-! # Stabilizer partners and the vacuum factor in the geometric fibre -/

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

variable {H K : Type*} {b : TargetMove (Poly V) (Poly W) H a} {i : K → H}
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [IsScalarTower ℂ (Poly V) A]
  {y : Module.End ℂ V} {φ : A →ₗ[ℂ] ℂ}
  {L : Type*} [Group L] {σ : L →* Module.End ℂ (Fibre M y)}
  {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M)}
  {h : Above φ x y}

/-- At a target stabilizer element, choose any partner in the source
such that the pair fixes the joint point.  Its vacuum scalar enters
both the action on functions and the action on the source fibre. -/
structure Partner (b : TargetMove (Poly V) (Poly W) H a) (u : G → M →+ M)
    (φ : A →ₗ[ℂ] ℂ) (σ : L →* Module.End ℂ (Fibre M y)) (k : H) where
  g : G
  scalar : ℂ
  pointwise : ∀ z, φ (b.move k (a g z)) = scalar * φ z
  fibre : Module.End ℂ (Fibre M y)
  act : ∀ m : M, fibre ((multiple _ (point y).asIdeal).mkQ m) =
    scalar • (multiple _ (point y).asIdeal).mkQ (u g m)
  normalizes : ∀ l, ∃ l', ∀ w, fibre (σ l w) = σ l' (fibre w)

namespace Partner

variable {k : H} (r : Partner b u φ σ k)

omit [Group G] [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A] [IsScalarTower ℂ (Poly V) A] in
theorem maps : moving σ ≤ (moving σ).comap r.fibre := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,w,_,rfl⟩
  obtain ⟨l',he⟩ := r.normalizes l
  change r.fibre _ ∈ moving σ
  rw [map_sub,he]
  exact diff_mem _ _ Submodule.mem_top

def descended (r : Partner b u φ σ k) : Module.End ℂ (Fibre M y ⧸ moving σ) :=
  (moving σ).mapQ (moving σ) r.fibre r.maps

variable (d : Transitive a u h ρ σ) (hf : Fixes b i x)
  (j : K) (r : Partner b u φ σ (i j))

include d in
theorem evaluates (z : tensorFibre x (Poly V) A M) :
    r.fibre (h.evaluate z) = h.evaluate (hf.joint M j (ρ r.g z)) := by
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul z m =>
    rw [d.pure _,Fixes.joint_tmul,h.evaluate_mk,h.evaluate_mk,map_smul,
      r.act,r.pointwise,mul_smul,smul_comm]
  | add v w hv hw => simp only [map_add,hv,hw]

theorem intertwines (z : Fibre (Theta (Poly V) (Poly W) a u) x) :
    d.fibreEquiv (hf.target u j z) = r.descended (d.fibreEquiv z) :=
  d.equivariant (hf.joint M j) r.fibre (hf.target u j) r.descended
    (hf.project_target j) (fun _ ↦ rfl) (hf.joint_commute d.pure j)
    r.g (evaluates d hf j r) z

include d hf in
theorem independent (s : Partner b u φ σ (i j)) : r.descended = s.descended := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := d.fibreEquiv.surjective z
  rw [← intertwines d hf j r,← intertwines d hf j s]

end Partner

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
