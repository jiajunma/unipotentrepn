import CombUnipotent.AC.LayerExtractor
import CombUnipotent.Analysis.IntegralFockSymbol

/-! # Separate the polynomial degree in a tensor symbol -/

noncomputable section
namespace BMSZ.AC.TensorSymbol
open Module TensorProduct Analysis.SectionTen.Moment Fock
open scoped Classical TensorProduct

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {ι W : Type} [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]
  (F : Layers V X)

/-- In weight n the coefficient of polynomial degree d has
source degree n - floor(d/2). -/
def project (ι : Type) (n : ℕ) : Pol ι ⊗[ℂ] X →ₗ[ℂ] Pol ι ⊗[ℂ] F.Gr :=
  TensorProduct.lift (combine (ι := ι) (Z := X →ₗ[ℂ] Pol ι ⊗[ℂ] F.Gr) fun d ↦
    ((TensorProduct.mk ℂ (Pol ι) F.Gr).comp (Slot ι d).subtype).compl₂ (extend F (n-d/2)))

theorem project_slot (n : ℕ) {d : ℕ} (p : Slot ι d) (x : X) :
    project F ι n (p.val ⊗ₜ[ℂ] x) = p.val ⊗ₜ[ℂ] extend F (n-d/2) x := by
  rw [project,TensorProduct.lift.tmul,combine_slot]
  rfl

theorem project_term {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    project F ι (d/2+m) (p.val ⊗ₜ[ℂ] x.val) = p.val ⊗ₜ[ℂ] F.term m x := by
  rw [project_slot,show d/2+m-d/2 = m by omega,extend_term]

/-- The only coefficient needed above the diagonal is zero.
Thus the map on symbols is independent of every extension. -/
theorem project_lower (n : ℕ) (z : Pol ι ⊗[ℂ] X)
    (hz : z ∈ level F (TensorProduct.mk ℂ (Pol ι) X) n) :
    project F ι (n+1) z = 0 := by
  have h : level F (TensorProduct.mk ℂ (Pol ι) X) n ≤ (project F ι (n+1)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,m,p,x,hm,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [TensorProduct.mk_apply,project_slot,
      show n+1-d/2 = n-d/2+1 by omega,extend_zero F _ _ (F.mono (show m ≤ n-d/2 by omega) x.prop),
      tmul_zero]
  exact LinearMap.mem_ker.mp (h hz)

variable (B : Raising F (TensorProduct.mk ℂ (Pol ι) X) W)

def inverse : B.layers.Gr →ₗ[ℂ] Pol ι ⊗[ℂ] F.Gr :=
  extract B.layers (project F ι) (project_lower F)

theorem inverse_term (n : ℕ) (z : B.layers.space n) :
    inverse F B (B.layers.term n z) = project F ι n z.val :=
  extract_term _ _ _ _ _

theorem inverse_pair (p : Pol ι) (z : F.Gr) :
    inverse F B (B.pair p z) = p ⊗ₜ[ℂ] z := by
  refine by_terms (F := F) (P := fun p z ↦ inverse F B (B.pair p z) = p ⊗ₜ[ℂ] z)
    ?_ ?_ ?_ ?_ ?_ p z
  · simp
  · intro p r z hp hr
    rw [map_add,LinearMap.add_apply,map_add,hp,hr,add_tmul]
  · simp
  · intro p u v hu hv
    rw [map_add,map_add,hu,hv,tmul_add]
  intro d p m x
  rw [B.pair_term,inverse_term]
  exact project_term F p x

end BMSZ.AC.TensorSymbol
