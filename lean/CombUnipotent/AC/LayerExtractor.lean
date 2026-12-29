import CombUnipotent.AC.TensorSectionSum
import CombUnipotent.AC.TensorLowerValue
import CombUnipotent.Analysis.IntegralFockDegree
import CombUnipotent.Analysis.IntegralGoodTerm

/-! # Recover homogeneous entries of a good filtration -/

noncomputable section
namespace BMSZ.AC.TensorSymbol
open Module TensorProduct Analysis.SectionTen.Moment Fock
open scoped Classical TensorProduct

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

variable (F : Layers V X) (p : ℕ → X →ₗ[ℂ] Y)

/-- A family of coefficient maps on the ambient space, summed only
on sections of finite support. -/
def collect : F.sections →ₗ[ℂ] Y where
  toFun z := ∑ᶠ i, p i (z.val i)
  map_add' z w := by
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    exact finsum_add_distrib (finite_terms p _ z.prop.2) (finite_terms p _ w.prop.2)
  map_smul' c z := by
    simp only [Submodule.coe_smul,Pi.smul_apply,map_smul,RingHom.id_apply,smul_finsum]

def extract (hp : ∀ i x, x ∈ F.space i → p (i+1) x = 0) : F.Gr →ₗ[ℂ] Y :=
  F.lower.liftQ (collect F p) fun z hz ↦
    LinearMap.mem_ker.mpr (lower_value p F.space F.start hp z.val (z.prop.1 0) hz)

theorem extract_term (hp : ∀ i x, x ∈ F.space i → p (i+1) x = 0)
    (n : ℕ) (x : F.space n) :
    extract F p hp (F.term n x) = p n x.val := pure_value p n x.val

/-- Off the filtration step the extension is arbitrary. Only its
restriction to that step will be used. -/
def extend (n : ℕ) : X →ₗ[ℂ] F.Gr := (F.term n).exists_extend.choose

theorem extend_term (n : ℕ) (x : F.space n) : extend F n x.val = F.term n x :=
  LinearMap.congr_fun (F.term n).exists_extend.choose_spec x

theorem extend_zero (n : ℕ) (x : X) (h : x ∈ F.space n) :
    extend F (n+1) x = 0 := by
  let t : F.space (n+1) := ⟨x,F.mono (Nat.le_succ _) h⟩
  exact (extend_term F (n+1) t).trans (F.term_zero _ t h)

end BMSZ.AC.TensorSymbol
