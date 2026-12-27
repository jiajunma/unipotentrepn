import CombUnipotent.Analysis.SphericalRootsSimple
import CombUnipotent.Analysis.SphericalRootsData

/-! # One simple root quotient and its triangular translation law -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Filter Topology

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  {C : Triangular.Chart B (ClassicalRoots.w o)}

theorem Simple.involutive (P : Simple R) (t : Coord R.rank) :
    P.reflect (P.reflect t) = t := by
  rw [Simple.reflect,P.reflect_root,Simple.reflect,neg_smul]
  abel

/-- Positive root chart and the kernel of the simple-root quotient.
In the nonreduced case the second block carries the central correction. -/
structure Factor {o : Order R n} (C : Triangular.Chart B (ClassicalRoots.w o)) (K : Subgroup G) where
  root : Simple R
  w : K
  u : Shell.Space root.m root.n → B
  cont : Continuous u
  zero : u 0 = 1
  cross : Coord root.m → Coord root.m → Coord root.n
  cross_cont : ∀ y, Continuous (fun x ↦ cross x y)
  law : ∀ x y, u x * u y = u (x.1+y.1,x.2+y.2+cross x.1 y.1)
  reflect : ∀ t, axis C t * w = (w : G) * axis C (root.reflect t)
  scale : ∀ t x, (C.axis t)⁻¹ * u x * C.axis t = u (Shell.shrink (root.α t) x)
  kernel : Subgroup B
  factor : ∀ b, C.H b = 0 → ∃ p ∈ kernel, ∃ y, b = p * u y
  normal : ∀ p ∈ kernel, ∀ x, u x * p * (u x)⁻¹ ∈ kernel
  positive : ∀ p ∈ kernel, ∃ q : B, C.H q = 0 ∧ (w : G) * p = (q : G) * w

namespace Factor
variable (F : Factor C K)

def translate (y x : Shell.Space F.root.m F.root.n) :
    Shell.Space F.root.m F.root.n := (x.1+y.1,x.2+y.2+F.cross x.1 y.1)

theorem translate_volume (y : Shell.Space F.root.m F.root.n) :
    MeasurePreserving (F.translate y) := by
  have hf : Continuous (F.translate y) :=
    (continuous_fst.add continuous_const).prodMk
      ((continuous_snd.add continuous_const).add ((F.cross_cont _).comp continuous_fst))
  refine ⟨hf.measurable,?_⟩
  have hd (a : Coord F.root.m) : Triangular.Scales (0 : Coord F.root.n)
      (fun z ↦ (F.translate y (a,z)).2) := by
    intro i x z _
    simp only [translate,Pi.zero_apply,neg_zero,exp_zero,one_mul,Pi.add_apply]
    ring
  rw [Triangular.map_fiber _ hf.measurable y.1 _ (fun _ ↦ rfl) hd]
  simp

theorem unipotent (b : B) (hb : C.H b = 0) :
    ∃ y, ∀ x, ∃ q : B, C.H q = 0 ∧
      (F.w : G) * F.u x * b = (q : G) * ((F.w : G) * F.u (F.translate y x)) := by
  obtain ⟨p,hp,y,he⟩ := F.factor b hb
  refine ⟨y,fun x ↦ ?_⟩
  obtain ⟨q,hq,hw⟩ := F.positive _ (F.normal p hp x)
  refine ⟨q,hq,?_⟩
  have hu : F.u (F.translate y x) = F.u x * F.u y := (F.law x y).symm
  rw [hu,← mul_assoc (q : G),← hw,he]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left]

theorem motion (b : B) :
    ∃ y, ∀ x, ∃ q : B, C.H q = F.root.reflect (C.H b) ∧
      (F.w : G) * F.u x * b = (q : G) * ((F.w : G) *
        F.u (F.translate y (Shell.shrink (F.root.α (C.H b)) x))) := by
  let t := C.H b
  let c := (C.axis t)⁻¹ * b
  have hc : C.H c = 0 := by rw [show c = _ from rfl,C.H_mul,C.H_inv,C.H_axis,show t = _ from rfl,neg_add_cancel]
  obtain ⟨y,h⟩ := F.unipotent c hc
  refine ⟨y,fun x ↦ ?_⟩
  obtain ⟨q,hq,he⟩ := h (Shell.shrink (F.root.α t) x)
  refine ⟨C.axis (F.root.reflect t) * q,by rw [C.H_mul,C.H_axis,hq,add_zero],?_⟩
  have hr := F.reflect (F.root.reflect t)
  rw [F.root.involutive] at hr
  have hh : (F.w : G) * F.u x * b = axis C (F.root.reflect t) *
      ((F.w : G) * F.u (Shell.shrink (F.root.α t) x) * c) := by
    rw [← mul_assoc,← mul_assoc,hr,← F.scale]
    simp only [axis,c,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]
  rw [hh,he,Subgroup.coe_mul,mul_assoc]
  rfl

end Factor
end BMSZ.Analysis.Positive.ClassicalRoots
