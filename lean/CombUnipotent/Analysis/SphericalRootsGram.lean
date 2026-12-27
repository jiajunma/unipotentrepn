import CombUnipotent.Analysis.SphericalRootsExtremal

/-! # The diagonal of the Gram operator on the extremal slots -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  {P : Simple R}
  {i : Fin (Module.finrank ℂ V)} {d : ℝ}

theorem scalar_apply {c : ℂ} (he : X (H.D.b i) = c • H.D.b i) :
    entry H i i X = c := by simp [entry_apply,he]

def Bracket (H : Seed C R) (P : Simple R) (X : Module.End ℂ V) (r : ℂ) : Prop :=
  X * C.theta X - C.theta X * X = r • gen H P.v

namespace Bracket
variable {r : ℂ} (b : Bracket H P X r)

include b in
theorem apply (v : V) :
    X (C.theta X v) = r • gen H P.v v + C.theta X (X v) :=
  DFunLike.congr_fun (sub_eq_iff_eq_add.mp b) v

include b in
theorem value (hi : Minor H P i) (hx : Deg H P d X) (hd : 0 < d) :
    X (C.theta X (H.D.b i)) = (r * exponent H P.v i : ℂ) • H.D.b i := by
  rw [b.apply,hi.kill hx hd,map_zero,add_zero,gen_basis,smul_smul]

include b in
theorem square (hi : Minor H P i) (hx : Deg H P 1 X) :
    let a := (exponent H P.v i : ℂ)
    entry H i i ((X * X) * (C.theta X * C.theta X)) = (2*r^2*a*(a+1)) := by
  intro a
  have he : gen H P.v (C.theta X (H.D.b i)) = (a+2) • C.theta X (H.D.b i) := by
    have hh := Acts.bracket_eq hx.theta P.v
    change C.theta X * gen H P.v - gen H P.v * C.theta X =
      (((-1:ℝ) * P.α P.v : ℝ):ℂ) • C.theta X at hh
    rw [P.coroot] at hh
    have hf := DFunLike.congr_fun (sub_eq_iff_eq_add'.mp hh) (H.D.b i)
    rw [mul_apply_eq_comp,gen_basis,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,mul_apply_eq_comp] at hf
    rw [eq_sub_iff_add_eq.mpr hf.symm,← sub_smul]
    norm_num [a]
  apply scalar_apply
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,b.apply,he,
    b.value hi hx one_pos,map_smul,map_add,map_smul,map_smul,map_smul,b.value hi hx one_pos]
  simp only [smul_smul,a]
  rw [← add_smul]
  congr 1
  ring

end Bracket

def mixed (C : ClassicalSpace V) (X Z : Module.End ℂ V) :=
  Z * (C.theta X * C.theta X) - (X * X) * C.theta Z

theorem gram_entry (hx : Deg H P 1 X) (hz : Deg H P 2 Z) (i) :
    entry H i i (gram C X Z) =
      1 - entry H i i (X * C.theta X) - entry H i i (Z * C.theta Z) +
      entry H i i ((X * X) * (C.theta X * C.theta X))/4 +
      entry H i i (mixed C X Z)/2 := by
  have he : entry H i i 1 = 1 := by simp [entry_apply]
  have h1 := hx.theta
  have h2 := hz.theta
  simp only [gram,quad,mixed,neg_mul,neg_neg,add_mul,mul_add,mul_neg,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,map_add,map_sub,map_smul,map_neg,smul_eq_mul,he,
    hx.diag one_ne_zero,hz.diag two_ne_zero,h1.diag (by norm_num),h2.diag (by norm_num),
    (hx.mul hx).diag (by norm_num),(h1.mul h1).diag (by norm_num),
    (hx.mul h2).diag (by norm_num),(hz.mul h1).diag (by norm_num),
    (hx.mul (h1.mul h1)).diag (by norm_num),((hx.mul hx).mul h1).diag (by norm_num)]
  ring

def basic (r z a : ℂ) := 1 - r*a - z*a + (r^2*a*(a+1))/2

theorem gram_minor {r z : ℂ} (b : Bracket H P X r) (f : Bracket H P Z z)
    (hx : Deg H P 1 X) (hz : Deg H P 2 Z) (hi : Minor H P i) :
    entry H i i (gram C X Z) =
      basic r z (exponent H P.v i) + entry H i i (mixed C X Z)/2 := by
  have hv : entry H i i (X * C.theta X) = r * exponent H P.v i :=
    scalar_apply (b.value hi hx one_pos)
  have hw : entry H i i (Z * C.theta Z) = z * exponent H P.v i :=
    scalar_apply (f.value hi hz two_pos)
  rw [gram_entry hx hz,hv,hw,b.square hi hx,basic]
  ring

end BMSZ.Analysis.Positive.ClassicalRoots.Native
