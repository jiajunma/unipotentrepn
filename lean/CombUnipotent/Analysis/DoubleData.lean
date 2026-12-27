import CombUnipotent.Analysis.AveragedAgain

/-!
# Construction of the two iterated pairings

The scalar assumptions concern three explicit functions. Absolute
integrability of the product is distinguished from integrability on
every individual slice, including the identity slices.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}

structure DoubleBounds (dh : Measure H) (dg : Measure G)
    (a : G → ℝ) (b : H × G → ℝ) (d : H → ℝ) : Prop where
  first : ∀ h, Integrable (fun g ↦ a g * b (h,g)) dg
  reverse : ∀ g, Integrable (fun h ↦ b (h,g) * d h) dh
  both : Integrable (fun z ↦ a z.2 * b z * d z.1) (dh.prod dg)

variable (P : Controlled A a) (Q : Controlled B b) (D : Controlled C d)
  {e : H} {i : G} (M : Move B e) (N : Move (B ∘ Prod.swap) i)

namespace DoubleBounds

theorem swapped [SFinite dh] [SFinite dg] (h : DoubleBounds dh dg a b d) :
    Integrable (fun z : G × H ↦ b z.swap * d z.2 * a z.1) (dg.prod dh) := by
  refine h.both.swap.congr (Filter.Eventually.of_forall ?_)
  intro p
  change a p.1 * b p.swap * d p.2 = _
  ring

end DoubleBounds

/-- The two first-step integrals and the two second-step integrals in (7.7). -/
structure Iterations (dh : Measure H) (dg : Measure G)
    (P : Controlled A a) (Q : Controlled B b) (D : Controlled C d)
    (M : Move B e) (N : Move (B ∘ Prod.swap) i) where
  source : Averages dg (P.along (measurable_snd (α := H))) Q
  target : Averages dh (Q.along measurable_swap) (D.along measurable_snd)
  left : source.OuterLeft (Move.const A e) M D dh
  right : target.OuterRight N (Move.const C i) P dg

namespace Iterations

theorem exists_of_bounds [SFinite dh] [SFinite dg] (h : DoubleBounds dh dg a b d) :
    Nonempty (Iterations dh dg P Q D M N) := by
  obtain ⟨S⟩ := Averages.exists_of_slices (P.along measurable_snd) Q h.first
  obtain ⟨T⟩ := Averages.exists_of_slices (Q.along measurable_swap) (D.along measurable_snd)
    h.reverse
  obtain ⟨L⟩ := S.outer_left_exists (Move.const A e) M D h.both
  obtain ⟨R⟩ := T.outer_right_exists N (Move.const C i) P h.swapped
  exact ⟨⟨S,T,L,R⟩⟩

variable {P Q D M N} (I : Iterations dh dg P Q D M N)

/-- First integrate the input representation against the original oscillator. -/
theorem left_formula (x y j u v z) :
    I.left.form (pureTensor (I.source.proj e (pureTensor x y)) j)
      (pureTensor (I.source.projDual e (pureTensor u v)) z) =
    ∫ h, ∫ g, A g x u * B (h,g) y v * C h j z ∂dg ∂dh :=
  I.source.outer_left_formula (Move.const A e) M D I.left x y j u v z

/-- First integrate the doubled oscillator against the trivial input. -/
theorem right_formula (x y j u v z) :
    I.right.form (pureTensor x (I.target.proj i (pureTensor y j)))
      (pureTensor u (I.target.projDual i (pureTensor v z))) =
    ∫ g, ∫ h, A g x u * B (h,g) y v * C h j z ∂dh ∂dg := by
  simp_rw [mul_assoc]
  exact I.target.outer_right_formula N (Move.const C i) P I.right x y j u v z

end Iterations
end BMSZ.Analysis
