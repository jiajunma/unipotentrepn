import CombUnipotent.Analysis.SphericalRootsProjection

/-! # Constructing the simple-root quotient and the translated splitting -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Topology Filter Polar.Tangent

variable {R : Signature} {n : ℕ} {o : Order R n} {P : Simple R}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Axis G R}

namespace Axis

theorem subset : A.N ≤ A.B := fun g hg ↦ by simpa [A.zero] using A.prod_mem hg 0

theorem vanishes {g : G} (hg : g ∈ A.N) : A.H g = 0 := by
  simpa only [A.zero,mul_one] using A.H_mul hg 0

theorem of_zero (b : A.B) (h : A.H b = 0) : (b:G) ∈ A.N := by
  have he : (A.tail b:G) = b := by simpa only [h,A.zero,mul_one] using A.tail_cancel b
  exact he ▸ (A.tail b).property

end Axis

namespace Block
variable (D : Block o P) (E : Germ A o)

def lift (x : X P) : A.B := ⟨D.u E x,Axis.subset (E.mem _)⟩

theorem constant (x : X P) (s : ℝ) : P.motion A s (D.u E x) = D.u E x := by
  rw [Simple.motion,D.scaled,map_smul,P.wall_zero,smul_zero]
  congr 1
  ext <;> simp [Shell.shrink,dilate]

theorem quotient (b : A.B) (hb : A.H b = 0) :
    ∃ p ∈ P.kernel A, ∃ y, b = p * D.lift E y := by
  have hn := Axis.of_zero b hb
  obtain ⟨x,hx⟩ := E.surjective ⟨b,hn⟩
  have he : E.u x = (b:G) := congrArg Subtype.val hx
  let y := D.extract (P.keep o x)
  have hy : D.u E y = E.u (P.keep o x) := by
    apply congrArg E.u
    exact D.read (by simpa only [one_smul] using P.fixed o x 1)
  refine ⟨b * (D.lift E y)⁻¹,?_,y,(inv_mul_cancel_right _ _).symm⟩
  refine ⟨A.N.mul_mem hn (A.N.inv_mem (E.mem (D.e y))),?_⟩
  have hl := P.limit o E x
  rw [he,← hy] at hl
  have hm (s : ℝ) : P.motion A s ((b:G) * (D.u E y)⁻¹) =
      P.motion A s b * (D.u E y)⁻¹ := by
    conv_rhs => rw [← D.constant E y s]
    simp only [Simple.motion,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  change Tendsto (fun s ↦ P.motion A s ((b:G) * (D.u E y)⁻¹)) _ _
  simp only [hm]
  simpa only [mul_inv_cancel] using hl.mul_const (D.u E y)⁻¹

theorem normal (p : A.B) (hp : p ∈ P.kernel A) (x : X P) :
    D.lift E x * p * (D.lift E x)⁻¹ ∈ P.kernel A := by
  have hx : D.u E x ∈ A.N := E.mem _
  refine ⟨A.N.mul_mem (A.N.mul_mem hx hp.1) (A.N.inv_mem hx),?_⟩
  have he (s : ℝ) : P.motion A s (D.u E x * p * (D.u E x)⁻¹) =
      D.u E x * P.motion A s p * (D.u E x)⁻¹ := by
    conv_rhs => rw [← D.constant E x s]
    simp only [Simple.motion,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  change Tendsto (fun s ↦ P.motion A s (D.u E x * p * (D.u E x)⁻¹)) _ _
  simp only [he]
  simpa only [mul_one,mul_inv_cancel] using
    (hp.2.const_mul (D.u E x)).mul_const (D.u E x)⁻¹

def factor [T2Space G] {J : Subgroup G} (w : J)
    (hr : ∀ t, A.a t * w = (w : G) * A.a (P.reflect t))
    (h : Monotone (ClassicalRoots.w o (height R))) : Factor (E.chart h) J where
  root := P
  w := w
  u := D.lift E
  cont := (D.cont E).subtype_mk _
  zero := Subtype.ext (D.zero E)
  cross := D.cross E
  cross_cont := D.cross_cont E
  law x y := Subtype.ext (D.law_eq E x y)
  reflect t := by rw [E.axis,E.axis,hr]
  scale t x := Subtype.ext (by
    change (ClassicalRoots.axis (E.chart h) t)⁻¹ * D.u E x * ClassicalRoots.axis (E.chart h) t = _
    rw [E.axis,D.scaled]
    rfl)
  kernel := P.kernel A
  factor := D.quotient E
  normal := D.normal E
  positive p hp := by
    have hz := P.reflected E w hr p hp
    exact ⟨⟨_,Axis.subset hz⟩,Axis.vanishes hz,(inv_mul_cancel_right _ _).symm⟩

variable {m : ℕ} {H B : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B} {V : Realization A T}

theorem immersed (U : RootPath V o) : Immersed T V.proj (D.u U.observable.germ) := by
  refine ⟨U.path.param D.e,rfl,?_⟩
  exact U.injective.comp D.inj

end Block
end BMSZ.Analysis.Positive.ClassicalRoots
