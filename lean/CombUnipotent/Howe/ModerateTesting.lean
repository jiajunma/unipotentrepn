import CombUnipotent.Howe.ModerateEnergy

/-!
# Moving all compact derivatives to one side

Compact derivatives are exactly skew. Testing a pair of compact
words can therefore be reduced to a test with just one word. For
the central operator, only one of the two derivatives is moved.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E I B : Type} [AddCommGroup E] [Module ℂ E] [Fintype I] [Fintype B]
  {p : Seminorm ℂ E} {J : Form E} {K : I → Module.End ℂ E}
  {P : B → Module.End ℂ E} {T : Module.End ℂ E}
variable {Z : Type} {l : Filter Z} {x y : Z → E}

def run (K : I → Module.End ℂ E) : List I → Module.End ℂ E
  | [] => 1
  | i :: w => K i * run K w

def Vanishes (K : I → Module.End ℂ E) (p : Seminorm ℂ E) (l : Filter Z) (x : Z → E) : Prop :=
  ∀ w, SmallAt p l (fun z ↦ run K w (x z))

def Tests (K : I → Module.End ℂ E) (J : Form E) (l : Filter Z) (x y : Z → E) : Prop :=
  ∀ w, Tendsto (fun z ↦ (J (run K w (x z)) (y z)).re) l (𝓝 0)

structure First (K : I → Module.End ℂ E) (P : B → Module.End ℂ E)
    (p : Seminorm ℂ E) (l : Filter Z) (x : Z → E) : Prop where
  base : Limited p l x
  compact : ∀ i, Limited p l (fun z ↦ K i (x z))
  split : ∀ k, Limited p l (fun z ↦ P k (x z))

namespace Axes

variable (a : Axes p J K P T)
include a

theorem commute_run (w : List I) (v : E) : T (run K w v) = run K w (T v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change T (K i (run K w v)) = K i (run K w (T v))
    rw [← ih]
    exact DFunLike.congr_fun (a.commute i).eq _

theorem move (h : Tests K J l x y) (u v : List I) :
    Tendsto (fun z ↦ (J (run K u (x z)) (run K v (y z))).re) l (𝓝 0) := by
  induction v generalizing u with
  | nil => exact h u
  | cons i v ih =>
    change Tendsto (fun z ↦ (J (run K u (x z)) (K i (run K v (y z)))).re) _ _
    have e := (ih (i :: u)).neg
    change Tendsto (fun z ↦ -(J (K i (run K u (x z))) (run K v (y z))).re) _ _ at e
    simpa only [a.skew i _ _,neg_neg,neg_zero] using e

theorem test (hk : ∀ i, SmallAt p l (fun z ↦ K i (x z)))
    (hp : ∀ k, SmallAt p l (fun z ↦ P k (x z))) (hy : First K P p l y) :
    Tendsto (fun z ↦ (J (T (x z)) (y z)).re) l (𝓝 0) := by
  have hc (i) := Defect.test a.square ((a.skew i).defect (p := p))
    le_rfl (hk i) hy.base (hy.compact i)
  have hn (k) : Tendsto (fun z ↦ (J (P k (P k (x z))) (y z)).re) l (𝓝 0) := by
    obtain ⟨C,hC,h⟩ := a.bounded k
    exact h.test a.square hC (hp k) hy.base (hy.split k)
  simp only [a.energy,map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply,
    Complex.sub_re,Complex.re_sum]
  simpa only [Finset.sum_const_zero,sub_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ ↦ hc i)).sub
      (tendsto_finsetSum Finset.univ (fun k _ ↦ hn k))

end Axes
end BMSZ.Howe.Moderate
