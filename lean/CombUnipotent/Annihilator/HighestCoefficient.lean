import CombUnipotent.Annihilator.VermaCentral

/-! # Highest coefficients in the shifted PBW basis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {ι : Type} (b : Basis ι ℂ B.b)

variable (ν : B.Weight)

/-- The coefficient of the empty word after putting the Borel
on the right and subtracting its character. -/
def highestCoefficient : Dual ℂ D.U := (R.splitBasis b ν).coord (0,0)

theorem empty_tail (s : Multiset R.positive) :
    R.highestCoefficient b ν (word R.lower s.toList) = if s = 0 then 1 else 0 := by
  rw [highestCoefficient,← R.split_zero b ν,Basis.coord_apply,Basis.repr_self_apply]
  simp [eq_comm]

theorem coefficient_one : R.highestCoefficient b ν 1 = 1 := by
  simpa [word] using R.empty_tail b ν 0

theorem top_central (c : Central R) (z : Subalgebra.center ℂ D.U) :
    R.highestCoefficient b ν z.val = c.χ ν z := by
  have h : R.highestCoefficient b ν (z.val - algebraMap ℂ D.U (c.χ ν z)) = 0 :=
    R.no_constant b ν (c.on_verma _ _) 0
  rwa [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,R.coefficient_one,
    smul_eq_mul,mul_one,sub_eq_zero] at h

theorem top_borel (u : D.U) (x : B.b) :
    R.highestCoefficient b ν (u * D.gen x.val) =
      R.highestCoefficient b ν u * (ν-R.rho) (B.pr x) := by
  have hm : u * (D.gen x.val - algebraMap ℂ D.U ((ν-R.rho) (B.pr x))) ∈ R.relations ν :=
    (R.relations ν).smul_mem u (Submodule.subset_span (Set.mem_range_self x))
  have h : R.highestCoefficient b ν _ = 0 := R.no_constant b ν hm 0
  rwa [mul_sub,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_sub,map_smul,
    smul_eq_mul,mul_comm _ (R.highestCoefficient b ν u),sub_eq_zero] at h

theorem top_borel_word (u : D.U) (l : List ι) :
    R.highestCoefficient b ν (u * word (fun i ↦ R.upper R.rho (b i)) l) =
    R.highestCoefficient b ν u * word (fun i ↦ (ν-R.rho) (B.pr (b i))) l := by
  induction l generalizing u with
  | nil => simp [word]
  | cons i l ih =>
    have he : R.upper R.rho (b i) = D.gen (b i).val := by
      rw [upper_eq,LieData.letter,sub_self,LinearMap.zero_apply,map_zero,sub_zero]
    rw [word_cons,word_cons,← mul_assoc,ih,he,R.top_borel,mul_assoc]

theorem top_word (s : Multiset R.positive) (t : Multiset ι) :
    R.highestCoefficient b ν (R.splitBasis b R.rho (s,t)) =
      (if s = 0 then 1 else 0) * word (fun i ↦ (ν-R.rho) (B.pr (b i))) t.toList := by
  rw [R.split_eq,R.top_borel_word,R.empty_tail]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
