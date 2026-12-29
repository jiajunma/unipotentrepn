import CombUnipotent.Annihilator.CentralMoment
import CombUnipotent.Annihilator.RootPowers
import CombUnipotent.Annihilator.WordPolarization

/-! # Recovery of arbitrary mixed orbit moments -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)
variable {Q : R.Lattice} {T : Tensors Q}

/-- Directions dual to the integral lattice, as an additive family. -/
def latticeEval (Q : R.Lattice) : Q.Q →+ (B.Weight → ℂ) :=
  ((B.weightEval.comp (R.dualElement K)).toAddMonoidHom).comp Q.Q.subtype

theorem append_lattice (l : List B.h) (s : List Q.Q) :
    word B.weightEval l * word (R.latticeEval K Q) s =
      word B.weightEval (l ++ s.map (fun δ ↦ R.dualElement K δ.val)) := by
  simp only [word,List.map_append,List.map_map,List.prod_append]
  rfl

variable [Fintype R.weyl] {μ ν : B.Weight}

theorem mixed_moments (hv : OrbitCharacters T)
    (hc : R.canonical.χ μ = R.canonical.χ ν)
    {d : ℕ} (h : Short (R.orbitDiff μ ν) d)
    (l : List B.h) (s : List Q.Q) (hl : l.length + s.length = d) :
    R.orbitDiff μ ν (word B.weightEval l * word (R.latticeEval K Q) s) = 0 := by
  induction l generalizing s with
  | nil =>
    rw [show word B.weightEval [] = 1 from rfl,one_mul]
    exact Powers.word_of_powers _ (R.latticeEval K Q)
      (R.lattice_moment K μ ν hv hc h) s (by simpa using hl)
  | cons H l ih =>
    rw [List.length_cons] at hl
    rw [word_cons,mul_assoc]
    have hm : H ∈ Submodule.span ℂ ({X : B.h | X.val ∈ center ℂ D.L} ∪
        Set.range (fun a : R.positive ↦ R.coroot a.val)) := by
      rw [R.coroot_span]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hz|⟨a,rfl⟩
      · rw [R.central_factor μ ν hc x hz,R.append_lattice,h _ (by
          rw [List.length_append,List.length_map]; omega),mul_zero]
      let δ : Q.Q := ⟨a.val,Q.roots (AddSubgroup.subset_closure a.prop)⟩
      obtain ⟨c,he⟩ := R.dual_coroot_multiple K a
      dsimp only
      rw [he,map_smul,smul_mul_assoc,map_smul]
      have hi := ih (δ::s) (by rw [List.length_cons]; omega)
      rw [word_cons,← mul_assoc,mul_comm (word B.weightEval l),mul_assoc] at hi
      exact (congrArg (c • ·) hi).trans (smul_zero _)
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add,add_mul,map_add,ha,hb,add_zero]
    | smul c _ _ ha => rw [map_smul,smul_mul_assoc,map_smul,ha,smul_zero]

theorem all_moments (hv : OrbitCharacters T)
    (hc : R.canonical.χ μ = R.canonical.χ ν) (l : List B.h) :
    R.orbitDiff μ ν (word B.weightEval l) = 0 := by
  obtain ⟨K⟩ := D.invariant_form B.reductive
  induction l using WellFounded.induction (measure (List.length (α := B.h))).wf with
  | _ l ih =>
    have h : Short (R.orbitDiff μ ν) l.length := fun s hs ↦ ih s hs
    simpa [word] using R.mixed_moments K hv hc h l [] (by simp)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
