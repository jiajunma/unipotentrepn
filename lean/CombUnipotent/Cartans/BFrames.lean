import CombUnipotent.Cartans.BEmbedding
import CombUnipotent.Cartans.BOrbits

/-! # Signed coordinate identifications before taking the two quotients -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum
variable {T A S R B G : Type}

namespace Assignment
def goodAt (x : Assignment T A) : Axes T A S R → Bool
  | .inl p => x.pairs p.1
  | .inr (.inl _) => true
  | .inr (.inr i) => (x.split i).half

theorem goodAt_image (w : RealWeyl T A S R) (x : Assignment T A) (i : Axes T A S R) :
    (w • x).goodAt ((realIncl w).π i) = x.goodAt i := by
  rcases i with ⟨i,b⟩ | (a|j)
  · change (w • x).pairs (w.1.1.1.val.π (i,b)).1 = x.pairs i
    rw [pair_index]
    exact pairs_image w x i
  · rfl
  · change ((w • x).split (w.1.1.2.π j)).half = _
    rw [split_image]
    rfl

theorem goodAt_bad [Fintype T] [Fintype A] (S R : Type) [Fintype S] [Fintype R]
    (x : Assignment T A) :
    occurrences (x.goodAt (S := S) (R := R)) false = x.badCount := by
  have h (i : A) : (if (x.split i).half = false then 1 else 0 : ℕ) =
      (if x.colors i = some false then 1 else 0) + (if x.colors i = some true then 1 else 0) := by
    unfold colors SplitSlot.color
    cases (x.split i).half <;> cases (x.split i).minus <;> simp
  simp only [badCount,t₁,c,d,occurrences_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,goodAt,sum_add_distrib]
  simp only [Bool.true_eq_false, ite_false, sum_const_zero,zero_add,two_mul,add_assoc]
  congr 1
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ ↦ h i)

end Assignment

abbrev IntegralWeyl (B G : Type) := SignedPerm B × SignedPerm G

/-- The signed identification ξ is recorded relative to an arbitrary reference bijection.
The component character in the assignment uses the positive-coordinate representative. -/
@[ext] structure Frame (e : B ⊕ G ≃ Axes T A S R) where
  chart : SignedPerm (Axes T A S R)
  data : Assignment T A
  compatible : ∀ i, data.goodAt (chart.π (e i)) = i.isRight

namespace Frame

variable {e : B ⊕ G ≃ Axes T A S R}

/-- A change of real Cartan coordinates. -/
def changeBy (w : RealWeyl T A S R) (v : Frame e) : Frame e where
  chart := realIncl w * v.chart
  data := w • v.data
  compatible i := (Assignment.goodAt_image w v.data _).trans (v.compatible i)

instance : MulAction (RealWeyl T A S R) (Frame e) where
  smul := changeBy
  one_smul v := Frame.ext (by change realIncl 1 * v.chart = _; rw [map_one,one_mul])
    (one_smul _ v.data)
  mul_smul w z v := Frame.ext
    (by change realIncl (w*z) * v.chart = _; rw [map_mul,mul_assoc]; rfl)
    (mul_smul _ _ v.data)

/-- Formula (4.5) in normalized coordinates. The character at the actual
base weight will carry the corresponding translation. -/
def rightBy (u : IntegralWeyl B G) (v : Frame e) : Frame e where
  chart := v.chart * (block e u)⁻¹
  data := v.data
  compatible i := by
    obtain ⟨j,hj⟩ := e.surjective ((block e u).π.symm (e i))
    change v.data.goodAt (v.chart.π ((block e u).π.symm (e i))) = _
    rw [← hj,v.compatible]
    have h := (fixes_symm _ _).mpr (block_fixes e u) (e i)
    rwa [← hj,coloring_apply,coloring_apply] at h

instance : MulAction (IntegralWeyl B G) (Frame e) where
  smul := rightBy
  one_smul v := Frame.ext (by change v.chart * (block e 1)⁻¹ = _; rw [map_one,inv_one,mul_one]) rfl
  mul_smul u w v := Frame.ext
    (by change v.chart * (block e (u*w))⁻¹ = _; rw [map_mul,mul_inv_rev,← mul_assoc]; rfl) rfl

theorem commuting (u : IntegralWeyl B G) (w : RealWeyl T A S R) (v : Frame e) :
    u • (w • v) = w • (u • v) := Frame.ext (mul_assoc _ _ _) rfl

theorem fiber (v z : Frame e) :
    (∃ u : IntegralWeyl B G, u • v = z) ↔ v.data = z.data := by
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  · intro he
    have hf : Wreath.Fixes (coloring e) (z.chart⁻¹ * v.chart).π := by
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      obtain ⟨k,hk⟩ := e.surjective (z.chart.π.symm (v.chart.π (e j)))
      change coloring e (z.chart.π.symm (v.chart.π (e j))) = _
      rw [← hk,coloring_apply,coloring_apply,← z.compatible,← v.compatible,hk,he]
      simp
    obtain ⟨u,hu⟩ := (block_range _ _).mpr hf
    refine ⟨u,Frame.ext ?_ he⟩
    change v.chart * (block e u)⁻¹ = z.chart
    rw [hu,mul_inv_rev,inv_inv,mul_inv_cancel_left]

end Frame

end BMSZ.Counting.CartanB
