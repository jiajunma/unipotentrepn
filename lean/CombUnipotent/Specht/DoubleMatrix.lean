import CombUnipotent.Specht.DoubleSupport
import CombUnipotent.CountingProof.SymmetricMetric

/-! # Testing a diagonal Weyl vector on pairs of polytabloids -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open LinearMap Representation

abbrev Fibre := model (spechtRep t) (spechtRep t)

def generator : Specht t := ⟨polytabloid t,mem_cyclic _ _⟩

theorem generator_ne : generator t ≠ 0 := fun h ↦
  polytabloid_ne_zero t (congrArg Subtype.val h)

theorem alternate (p : columnGroup t) :
    spechtRep t p.val (generator t) = signC p.val • generator t :=
  Subtype.ext (polytabloid_alternating t p)

variable {t} (M : Metric (spechtRep t))

def coeff (s : Frames n) : Fibre t →ₗ[ℂ] ℂ where
  toFun F := M.B (F.val s (generator t)) (generator t)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem coeff_shift (F : Fibre t) (s : Frames n) (p q : Perm (Fin n)) :
    coeff M (s * both p q) F =
      M.B (F.val s (spechtRep t p (generator t))) (spechtRep t q (generator t)) := by
  change M.B (F.val (s * both p q) _) _ = _
  rw [← M.inv q,frame]

theorem coeff_column (F : Fibre t) (s : Frames n) (p q : columnGroup t) :
    coeff M (s * both p.val q.val) F = signC p.val * signC q.val * coeff M s F := by
  rw [coeff_shift,alternate,alternate,map_smul,map_smul,map_smul,LinearMap.smul_apply]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem generator_ext {f : Specht t →ₗ[ℂ] ℂ}
    (h : ∀ p, f (spechtRep t p (generator t)) = 0) (x : Specht t) : f x = 0 := by
  let := specht_irreducible t
  have he (A : Module.End ℂ (Specht t)) : f (A (generator t)) = 0 := by
    refine end_induction (spechtRep t) (P := fun A ↦ f (A (generator t)) = 0) h ?_ ?_ A
    · intro X Y hx hy; rw [LinearMap.add_apply,map_add,hx,hy,add_zero]
    · intro c Y hy; rw [LinearMap.smul_apply,map_smul,hy,smul_zero]
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℂ (generator_ne t)
  simpa [ha] using he (a.smulRight x)

theorem coeff_detect (F : Fibre t) (h : ∀ s, coeff M s F = 0) : F = 0 := by
  apply Subtype.ext
  funext s
  apply LinearMap.ext
  intro x
  change F.val s x = 0
  apply M.nd.1
  intro y
  refine generator_ext (f := M.B (F.val s x)) ?_ y
  intro q
  rw [M.sym]
  refine generator_ext (f := (M.B (spechtRep t q (generator t))).comp (F.val s)) ?_ x
  intro p
  rw [comp_apply,M.sym,← coeff_shift]
  exact h _

end BMSZ.Counting.Diagonal
