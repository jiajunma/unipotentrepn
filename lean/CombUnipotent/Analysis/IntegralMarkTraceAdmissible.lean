import CombUnipotent.Analysis.IntegralMarkTraceScale

/-! # Admissibility and the half-vacuum identity in Lemma 8.23 -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}

def vacuumTwice (C : ClassicalSpace V) (D : ClassicalSpace W)
    (p : Module.End ℂ V) (q : Module.End ℂ W) :=
  ((D.gradingSignature.2:ℂ) - D.gradingSignature.1) * tr p (C.S.eigenspace 1) +
  ((C.gradingSignature.1:ℂ) - C.gradingSignature.2) * tr q (D.S.eigenspace 1)

theorem Joint.vacuum (m : Joint C D f p q) (hd : C.IsHoweDual D) :
    vacuumTwice C D p q = -tr (action p q) (C.polarization D) := by
  have he : restricted (m.stable hd) =
      C.targetAction D hd ⟨p,m.left⟩ + C.sourceAction D hd ⟨q,m.right⟩ := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    ext x
    change q (b.val x) - b.val (p x) = -(b.val (p x)) + q (b.val x)
    abel
  rw [vacuumTwice,(m.stable hd).trace,he,map_add,C.trace_targetAction,C.trace_sourceAction,
    (stable_grade m.left 1).trace,(stable_grade m.right 1).trace]
  change _ = -(((D.gradingSignature.1:ℂ) - D.gradingSignature.2) *
      LinearMap.trace ℂ _ (restricted (stable_grade m.left 1)) +
    ((C.gradingSignature.2:ℂ) - C.gradingSignature.1) *
      LinearMap.trace ℂ _ (restricted (stable_grade m.right 1)))
  ring

def sourceBit (γ : RootType) : ℤ :=
  if γ = .Bplus ∨ γ = .Bminus then 1 else 0

def rowWeight (r : Reading s y E η χ) (q : Module.End ℂ W) (n : ℕ) :=
  (r.power n 1 : ℂ) * rowTrace D y q n 1 + (r.power n (-1) : ℂ) * rowTrace D y q n (-1)

/-- Twice the infinitesimal character of the source line read on the Levi
of Section 9.3, including the genuine half-determinant. -/
def weightTwice (r : Reading s y E η χ) (γ : RootType) (q : Module.End ℂ W) :=
  (sourceBit γ:ℂ) * tr q (D.S.eigenspace 1) + 2 * ∑ n ∈ r.support, rowWeight r q n

/-- The Lie algebra square condition of Definition 4.2 in these coordinates. -/
def Admissible (r : Reading s y E η χ) (γ : RootType) :=
  ∀ q ∈ central D y, weightTwice r γ q = tr (ad q) (central D y)

variable {xs : DualPart} (r : Reading s (C.momentRight D f) E η χ)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hx : HasColumns (C.momentLeft D f) xs)
  (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
  (h : DualPart.RegularDescent xs (finrank ℂ W))

include hd hf hx hy h in
theorem Joint.lemma_8_23 (m : Joint C D f p q) (ha : Admissible r γ) :
    vacuumTwice C D p q + weightTwice r γ q =
      tr (ad p) (central C (C.momentLeft D f)) := by
  rw [m.vacuum hd,ha q m.second,← m.lemma_8_22 hd hf hx hy h]
  abel

theorem deleted_weight (hq : q ∈ deleted D f) (γ : RootType) :
    weightTwice r γ q =
      ((sourceBit γ:ℂ) + 2 * (r.power 0 1 - (r.power 0 (-1):ℂ))) *
      tr q (D.S.eigenspace 1) := by
  rw [weightTwice,Finset.sum_eq_single 0]
  · rw [rowWeight,deleted_row hq,deleted_row hq,trace_opposite hq.1]
    ring
  · rintro (_|n) _ hn
    · contradiction
    simp only [rowWeight,rowTrace,deleted_end_succ hq,sub_zero,mul_zero,add_zero]
  · intro hz
    simp only [rowWeight,r.zero 0 hz,Int.cast_zero,zero_mul,zero_add]

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
