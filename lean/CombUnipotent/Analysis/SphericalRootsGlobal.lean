import CombUnipotent.Analysis.SphericalRootsGerm

/-! # Constructing the full triangular model from the germ -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Germ
open RootDensity Topology

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Axis G R} (E : Germ A o)

def split : (Coord R.rank × Coord n) ≃ₜ A.B :=
  ((Homeomorph.refl _).prodCongr E.coordinates).trans A.split

theorem val (t x) : (E.split (t,x) : G) = E.u x * A.a t := rfl

theorem base (t) : (E.split (t,0) : G) = A.a t := by rw [E.val,E.zero,one_mul]

theorem multiply (t x s y) :
    E.split (t,x) * E.split (s,y) =
      E.split (t+s,E.law (x,dilate (w o (-t)) y)) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,E.val,E.val,E.val,E.law_mul,← E.scale,A.neg,inv_inv,A.add]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem add (b c : A.B) : (E.split.symm (b*c)).1 =
    (E.split.symm b).1 + (E.split.symm c).1 := by
  obtain ⟨⟨t,x⟩,rfl⟩ := E.split.surjective b
  obtain ⟨⟨s,y⟩,rfl⟩ := E.split.surjective c
  rw [E.multiply,E.split.symm_apply_apply,E.split.symm_apply_apply,E.split.symm_apply_apply]

theorem translates (h : Monotone (w o (height R))) (b : A.B) (t) :
    Triangular.Translates (fun z ↦ (E.split.symm (E.split (t,z) * b)).2) := by
  obtain ⟨⟨s,y⟩,rfl⟩ := E.split.surjective b
  simp only [E.multiply,E.split.symm_apply_apply]
  exact E.triangular h _

theorem conjugate (t s z) : (E.split (t,0))⁻¹ * E.split (s,z) * E.split (t,0) =
    E.split (s,dilate (w o t) z) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,E.base,E.val,E.val,← E.scale]
  simp only [mul_assoc]
  rw [(A.commute s t).eq]

def chart (h : Monotone (w o (height R))) : Triangular.Chart A.B (w o) where
  split := E.split
  add := E.add
  right := E.translates h
  one := Subtype.ext ((E.base _).trans A.zero)
  conjugate := E.conjugate

variable (h : Monotone (w o (height R))) {K : Subgroup G}

theorem axis (t) : ClassicalRoots.axis (E.chart h) t = A.a t := E.base _

theorem compact_iff (k : G) : k ∈ compactPart (E.chart h) K ↔
    k ∈ K ∧ ∀ s : ℝ, Commute (A.a (s • height R)) k := by
  rw [ClassicalRoots.compact_iff]
  simp only [ray,E.axis,Commute,SemiconjBy]

theorem normal (ha : ∀ m : K, (∀ s : ℝ, Commute (A.a (s • height R)) (m : G)) →
    ∀ t, ∃ s, (m : G)*A.a t*(m : G)⁻¹ = A.a s) :
    compactPart (E.chart h) K ≤ Subgroup.normalizer (A.B : Set G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro m hm b hb
  obtain ⟨hk,hc⟩ := (E.compact_iff h m).mp hm
  exact A.normal_B hc (ha ⟨m,hk⟩ hc) hb

theorem reverse (u : K) (hu : ∀ s : ℝ,
    A.a (s • height R) * (u : G) = (u : G) * A.a (-(s • height R))) :
    Reverses (E.chart h) u := by
  intro s
  rw [ray,E.axis,hu,A.neg]

end BMSZ.Analysis.Positive.ClassicalRoots.Germ
