import CombUnipotent.Analysis.SphericalRootsGrading

/-! # The subgroup contracted by a regular ray and the split axis -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Filter Topology
open scoped Pointwise

variable {R : Signature} {G : Type*} [Group G] [TopologicalSpace G]

/-- The probe is given in a defining weight basis by the diagonal
entries of weights eᵢ, including the split rank-one torus with no roots. -/
structure Axis (G : Type*) [Group G] [TopologicalSpace G] (R : Signature) where
  a : Coord R.rank → G
  cont : Continuous a
  add : ∀ t s, a (t+s) = a t * a s
  diag : G → Coord R.rank
  continuous : Continuous diag
  value : ∀ t i, diag (a t) i = exp (t i)
  invariant : ∀ g t, diag ((a t)⁻¹ * g * a t) = diag g

namespace Axis
variable (A : Axis G R)

theorem zero : A.a 0 = 1 := by
  have h := A.add 0 0
  rw [add_zero] at h
  exact (mul_left_cancel ((mul_one (A.a 0)).trans h)).symm

theorem neg (t : Coord R.rank) : A.a (-t) = (A.a t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← A.add,neg_add_cancel,A.zero])

theorem commute (t s : Coord R.rank) : Commute (A.a t) (A.a s) := by
  rw [Commute,SemiconjBy,← A.add,add_comm,A.add]

def flow (s : ℝ) (g : G) :=
  (A.a (s • height R))⁻¹ * g * A.a (s • height R)

variable [IsTopologicalGroup G]

def N : Subgroup G where
  carrier := {g | Tendsto (fun s ↦ A.flow s g) atTop (𝓝 1)}
  one_mem' := by
    change Tendsto (fun s ↦ A.flow s 1) atTop (𝓝 1)
    simp only [flow,mul_one,inv_mul_cancel]
    exact tendsto_const_nhds
  mul_mem' := by
    intro g h hg hh
    change Tendsto (fun s ↦ A.flow s g) atTop (𝓝 1) at hg
    change Tendsto (fun s ↦ A.flow s h) atTop (𝓝 1) at hh
    change Tendsto (fun s ↦ A.flow s (g*h)) atTop (𝓝 1)
    simpa only [flow,mul_one,mul_assoc,mul_inv_cancel_left] using hg.mul hh
  inv_mem' := by
    intro g hg
    change Tendsto (fun s ↦ A.flow s g) atTop (𝓝 1) at hg
    change Tendsto (fun s ↦ A.flow s g⁻¹) atTop (𝓝 1)
    simpa only [flow,inv_one,mul_inv_rev,inv_inv,mul_assoc] using hg.inv

theorem limit {g : G} (hg : g ∈ A.N) : Tendsto (fun s ↦ A.flow s g) atTop (𝓝 1) := hg

theorem normalize {g : G} (hg : g ∈ A.N) (m : G)
    (hm : ∀ s : ℝ, Commute (A.a (s • height R)) m) : m*g*m⁻¹ ∈ A.N := by
  have he (s : ℝ) : A.flow s (m*g*m⁻¹) = m * A.flow s g * m⁻¹ := by
    rw [flow,flow,← mul_assoc,← mul_assoc,(hm s).inv_left.eq,mul_assoc _ m⁻¹,
      (hm s).inv_right.symm.eq]
    simp only [mul_assoc]
  change Tendsto (fun s ↦ A.flow s (m*g*m⁻¹)) atTop (𝓝 1)
  simp only [he]
  simpa only [mul_one,mul_inv_cancel] using ((A.limit hg).const_mul m).mul_const m⁻¹

theorem normal {g : G} (hg : g ∈ A.N) (t : Coord R.rank) : A.a t*g*(A.a t)⁻¹ ∈ A.N :=
  A.normalize hg _ (fun _ ↦ A.commute _ _)

def B : Subgroup G where
  carrier := (A.N : Set G) * Set.range A.a
  one_mem' := Set.mem_mul.mpr ⟨1,A.N.one_mem,1,⟨0,A.zero⟩,one_mul 1⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨x,hx,_,⟨t,rfl⟩,rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨y,hy,_,⟨s,rfl⟩,rfl⟩ := Set.mem_mul.mp hh
    exact Set.mem_mul.mpr ⟨_,A.N.mul_mem hx (A.normal hy t),_,⟨t+s,rfl⟩,
      by simp only [A.add,mul_assoc,inv_mul_cancel_left]⟩
  inv_mem' := by
    intro g hg
    obtain ⟨x,hx,_,⟨t,rfl⟩,rfl⟩ := Set.mem_mul.mp hg
    exact Set.mem_mul.mpr ⟨_,A.normal (A.N.inv_mem hx) (-t),_,⟨-t,rfl⟩,
      by rw [inv_mul_cancel_right,A.neg,mul_inv_rev]⟩

theorem read {g : G} (hg : g ∈ A.B) : ∃ x ∈ A.N, ∃ t, x * A.a t = g := by
  obtain ⟨x,hx,_,⟨t,rfl⟩,rfl⟩ := Set.mem_mul.mp hg
  exact ⟨x,hx,t,rfl⟩

theorem prod_mem {g : G} (hg : g ∈ A.N) (t) : g*A.a t ∈ A.B :=
  Set.mem_mul.mpr ⟨g,hg,_,⟨t,rfl⟩,rfl⟩

def H (g : G) : Coord R.rank := fun i ↦ log (A.diag g i)

theorem diag_mul {g : G} (hg : g ∈ A.N) (t) (i) : A.diag (g*A.a t) i = exp (t i) := by
  rw [← A.value]
  have ht := ((A.continuous.tendsto _).comp ((A.limit hg).mul_const (A.a t)))
  rw [one_mul] at ht
  have he (s : ℝ) : A.diag (A.flow s g * A.a t) = A.diag (g*A.a t) := by
    rw [flow,mul_assoc _ (A.a (s • height R)),(A.commute _ _).eq,
      ← mul_assoc,mul_assoc _ g,A.invariant]
  exact congrFun (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht
    (Eventually.of_forall fun s ↦ (he s).symm)) i

theorem H_mul {g : G} (hg : g ∈ A.N) (t) : A.H (g*A.a t) = t :=
  funext fun i ↦ (congrArg log (A.diag_mul hg t i)).trans (log_exp _)

theorem H_cont : Continuous (fun b : A.B ↦ A.H b) := by
  apply continuous_pi
  intro i
  refine (((continuous_apply i).comp (A.continuous.comp continuous_subtypeVal))).log ?_
  intro b
  obtain ⟨x,hx,t,he⟩ := A.read b.property
  change A.diag b i ≠ 0
  rw [← he,A.diag_mul hx]
  exact (exp_pos _).ne'

def tail (b : A.B) : A.N := by
  refine ⟨(b : G) * (A.a (A.H b))⁻¹,?_⟩
  obtain ⟨x,hx,t,he⟩ := A.read b.property
  rw [← he,A.H_mul hx,mul_inv_cancel_right]
  exact hx

theorem tail_cont : Continuous A.tail :=
  (continuous_subtypeVal.mul (A.cont.comp A.H_cont).inv).subtype_mk _

theorem tail_prod {g : G} (hg : g ∈ A.N) (t) :
    A.tail ⟨g * A.a t,A.prod_mem hg t⟩ = ⟨g,hg⟩ := by
  apply Subtype.ext
  change g * A.a t * (A.a (A.H (g * A.a t)))⁻¹ = g
  rw [A.H_mul hg,mul_inv_cancel_right]

theorem tail_cancel (b : A.B) : (A.tail b : G) * A.a (A.H b) = b :=
  inv_mul_cancel_right _ _

def split : (Coord R.rank × A.N) ≃ₜ A.B where
  toFun p := ⟨(p.2 : G) * A.a p.1,A.prod_mem p.2.property _⟩
  invFun b := (A.H b,A.tail b)
  left_inv p := Prod.ext (A.H_mul p.2.property _) (A.tail_prod p.2.property _)
  right_inv b := Subtype.ext (A.tail_cancel b)
  continuous_toFun := ((continuous_subtypeVal.comp continuous_snd).mul
    (A.cont.comp continuous_fst)).subtype_mk _
  continuous_invFun := A.H_cont.prodMk A.tail_cont

theorem normal_B {m : G} (hm : ∀ s : ℝ, Commute (A.a (s • height R)) m)
    (ha : ∀ t, ∃ t', m*A.a t*m⁻¹ = A.a t') {b : G} (hb : b ∈ A.B) :
    m*b*m⁻¹ ∈ A.B := by
  obtain ⟨x,hx,t,rfl⟩ := A.read hb
  obtain ⟨s,hs⟩ := ha t
  have he := A.prod_mem (A.normalize hx m hm) s
  simpa only [← hs,mul_assoc,inv_mul_cancel_left] using he

end Axis
end BMSZ.Analysis.Positive.ClassicalRoots
