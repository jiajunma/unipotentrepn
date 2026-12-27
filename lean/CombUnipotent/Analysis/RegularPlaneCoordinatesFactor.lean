import CombUnipotent.Analysis.RegularPlaneCoordinates

/-!
# A compact subgroup and a real one-parameter subgroup

Neither continuity of the signed coordinate nor properness of the
length is an input. We use compactness for closedness of strips and
Baire's theorem to control the coordinate near every point.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Decomposition (G : Type*) [Group G] [TopologicalSpace G] where
  K : Subgroup G
  compact : IsCompact (K : Set G)
  a : ℝ → G
  cont : Continuous a
  add : ∀ t r, a (t+r) = a t * a r
  cover : ∀ x, ∃ t, ∃ k ∈ K, x = a t * k
  normalize : ∀ k ∈ K, ∀ t, ∃ r, |r| = |t| ∧ k * a t = a r * k

namespace Decomposition
variable (D : Decomposition G)

theorem zero : D.a 0 = 1 := by
  have h := D.add 0 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem neg (r : ℝ) : D.a (-r) = (D.a r)⁻¹ := by
  apply mul_left_cancel (a := D.a r)
  rw [← D.add,add_neg_cancel,D.zero,mul_inv_cancel]

/-- A compact-left factorization gives the required compact-right one. -/
def ofLeft (K : Subgroup G) (hK : IsCompact (K : Set G)) (a : ℝ → G)
    (hc : Continuous a) (ha : ∀ t r, a (t+r) = a t * a r)
    (h : ∀ x, ∃ k ∈ K, ∃ t, x = k * a t)
    (hn : ∀ k ∈ K, ∀ t, ∃ r, |r| = |t| ∧ k * a t = a r * k) :
    Decomposition G where
  K := K
  compact := hK
  a := a
  cont := hc
  add := ha
  normalize := hn
  cover x := by
    obtain ⟨k,hk,t,ht⟩ := h x
    obtain ⟨r,_,hr⟩ := hn k hk t
    exact ⟨r,k,hk,ht.trans hr⟩

def t (x : G) : ℝ := (D.cover x).choose

theorem factor (x : G) : ∃ k ∈ D.K, x = D.a (D.t x) * k := (D.cover x).choose_spec

def Separated := ∀ r, D.a r ∈ D.K → r = 0

theorem separated_of_abs
    (h : ∀ t r k l, k ∈ D.K → l ∈ D.K → D.a t * k = D.a r * l → |t| = |r|) :
    D.Separated := by
  intro r hr
  have he := h r 0 1 (D.a r) D.K.one_mem hr (by simp [D.zero])
  simpa using he

theorem separated_of_abs_left
    (h : ∀ t r k l, k ∈ D.K → l ∈ D.K → k * D.a t = l * D.a r → |t| = |r|) :
    D.Separated := by
  intro r hr
  have he := h r 0 1 (D.a r) D.K.one_mem hr (by simp [D.zero])
  simpa using he

variable {D} (hs : D.Separated)
include hs

theorem coordinate (r : ℝ) {k} (hk : k ∈ D.K) : D.t (D.a r * k) = r := by
  obtain ⟨l,hl,he⟩ := D.factor (D.a r * k)
  apply sub_eq_zero.mp
  apply hs
  have eq : D.a (D.t (D.a r * k) - r) = k*l⁻¹ := by
    rw [sub_eq_neg_add,D.add,D.neg]
    apply mul_left_cancel (a := D.a r)
    rw [← mul_assoc,mul_inv_cancel,one_mul,← mul_assoc]
    exact (eq_mul_inv_iff_mul_eq).mpr he.symm
  rw [eq]
  exact D.K.mul_mem hk (D.K.inv_mem hl)

theorem shift (r : ℝ) (x : G) : D.t (D.a r * x) = r + D.t x := by
  obtain ⟨k,hk,hx⟩ := D.factor x
  rw [← coordinate hs (r+D.t x) hk,D.add,mul_assoc,← hx]

theorem distance (g x : G) : |D.t (g⁻¹*x)| = |D.t x - D.t g| := by
  obtain ⟨k,hk,hg⟩ := D.factor g
  obtain ⟨l,hl,hx⟩ := D.factor x
  obtain ⟨r,hr,he⟩ := D.normalize _ (D.K.inv_mem hk) (D.t x - D.t g)
  have hu : g⁻¹*x = D.a r * (k⁻¹*l) := by
    rw [sub_eq_neg_add,D.add,D.neg] at he
    calc
      _ = k⁻¹ * ((D.a (D.t g))⁻¹ * D.a (D.t x)) * l := by
        conv_lhs => rw [hg,hx]
        group
      _ = _ := by rw [he,mul_assoc]
  rw [hu,coordinate hs r (D.K.mul_mem (D.K.inv_mem hk) hl),hr]

variable [IsTopologicalGroup G]

theorem proper (S : Set ℝ) (hS : IsCompact S) : IsCompact (D.t ⁻¹' S) := by
  have he : D.t ⁻¹' S = (fun z : ℝ × G ↦ D.a z.1 * z.2) '' (S ×ˢ D.K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,he⟩ := D.factor x
      exact ⟨(D.t x,k),⟨hx,hk⟩,he.symm⟩
    · rintro ⟨⟨r,k⟩,⟨hr,hk⟩,rfl⟩
      change D.t (D.a r * k) ∈ S
      rwa [coordinate hs r hk]
  rw [he]
  exact (hS.prod D.compact).image ((D.cont.comp continuous_fst).mul continuous_snd)

variable [T2Space G] [BaireSpace G]

theorem continuous : Continuous D.t := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  let B := fun q : ℚ ↦ D.t ⁻¹' Set.Icc (q - ε/4) (q + ε/4)
  have hc (q) : IsClosed (B q) := (proper hs _ isCompact_Icc).isClosed
  have hu : ⋃ q, B q = Set.univ := by
    ext y
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    obtain ⟨q,hl,hr⟩ := exists_rat_btwn
      (show D.t y - ε/4 < D.t y + ε/4 by linarith)
    exact ⟨q,by change (q:ℝ)-ε/4 ≤ D.t y ∧ D.t y ≤ (q:ℝ)+ε/4; constructor <;> linarith⟩
  obtain ⟨q,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have hv : Tendsto (fun y ↦ z * (x⁻¹*y)) (𝓝 x) (𝓝 z) := by
    simpa [ContinuousAt] using (show Continuous (fun y ↦ z * (x⁻¹*y)) by fun_prop).continuousAt (x := x)
  filter_upwards [hv (mem_interior_iff_mem_nhds.mp hz)] with y hy
  have hz' : (q:ℝ)-ε/4 ≤ D.t z ∧ D.t z ≤ (q:ℝ)+ε/4 := interior_subset hz
  change (q:ℝ)-ε/4 ≤ D.t (z*(x⁻¹*y)) ∧ D.t (z*(x⁻¹*y)) ≤ (q:ℝ)+ε/4 at hy
  rw [Real.dist_eq,← distance hs x y,← inv_mul_cancel_left z (x⁻¹*y),distance hs z]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def axis (hs : D.Separated) : Axis G where
  t := D.t
  cont := continuous hs
  proper := proper hs
  shift r := ⟨D.a r,shift hs r⟩
  dist := distance hs

end Decomposition
end BMSZ.Analysis.Positive.RegularPlane
