import CombUnipotent.Analysis.IntegralMarkStarAlternating

/-! # The two quaternionic kernels carry trivial twisted characters -/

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

theorem removed_alternating (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hD : D.d = 1) (hε : D.ε = -1)
    (m : s.Matches t f i k) (ha : a*a = 1) :
    detOn (s.rep i) (removed C D f a) = 1 := by
  let A := removed C D f a
  have h : (D.B.restrict A).Nondegenerate := by
    constructor
    · intro x hx
      exact Subtype.ext (deleted_nondegenerate hd hf hk hD ha _ x.prop
        (fun y hy ↦ (reflexive D) _ _ (hx ⟨y,hy⟩)))
    · intro x hx
      exact Subtype.ext (deleted_nondegenerate hd hf hk hD ha _ x.prop
        (fun y hy ↦ hx ⟨y,hy⟩))
  rw [(m.stable_removed a).det]
  apply alternating_det h _ (fun x y ↦ (s.compact i).1 x.val y.val)
  intro x y
  change D.B x.val y.val = - D.B y.val x.val
  rw [D.B_swap y.val x.val,hε,neg_one_mul]

/-- Linear half-character condition, with no metaplectic correction. -/
def LinearAdmissible (r : Reading s y E 1 χ) :=
  ∀ q ∈ central D y, 2 * ∑ n ∈ r.support, rowWeight r q n = tr (ad q) (central D y)

omit [FiniteDimensional ℂ W] in
theorem LinearAdmissible.toAdmissible {r : Reading s y E 1 χ}
    (ha : LinearAdmissible r) (hγ : γ = .D ∨ γ = .C) : Admissible r γ := by
  intro q hq
  rcases hγ with rfl|rfl <;> simpa [weightTwice,sourceBit] using ha q hq

/-- C* and D* have the linear character formulas of D and C, respectively.
Only the character normalization is shared. -/
def StarVacuum (s : Cover G D) (t : Cover H C) :=
  (D.d = -1 → (∀ i, s.vacuum i =
    gradeDet D (s.rep i) 1 ^ (((C.gradingSignature.1:ℤ)-C.gradingSignature.2)/2)) ∧
    (∀ k, t.vacuum k = 1)) ∧
  (D.d = 1 → (∀ i, s.vacuum i = 1) ∧
    (∀ k, t.vacuum k =
      gradeDet C (t.rep k) 1 ^ (-(((D.gradingSignature.1:ℤ)-D.gradingSignature.2)/2))))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem StarVacuum.cStar (v : StarVacuum s t) (hD : D.d = -1) :
    Vacuum s t .D D.gradingSignature C.gradingSignature 1 1 := by
  obtain ⟨h₁,h₂⟩ := v.1 hD
  exact ⟨fun i ↦ ⟨h₁ i,rfl⟩,fun k ↦ ⟨h₂ k,rfl⟩,by simp,by simp⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem StarVacuum.dStar (v : StarVacuum s t) (hD : D.d = 1) :
    Vacuum s t .C D.gradingSignature C.gradingSignature 1 1 := by
  obtain ⟨h₁,h₂⟩ := v.2 hD
  exact ⟨fun i ↦ ⟨h₁ i,rfl⟩,fun k ↦ ⟨h₂ k,rfl⟩,by simp,by simp⟩

theorem survives_star {xs : DualPart} (r : Reading s (C.momentRight D f) E 1 χ)
    (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (hε : D.ε = -D.d)
    (v : StarVacuum s t) (ha : LinearAdmissible r) : Survives s f χ := by
  have hk := full_image hd h hx hy
  rcases D.d_cases with hD|hD
  · intro l
    have m := s.stabilizer_matches t l
    have hu := deleted_rows hd hf hk s t l
    rw [hD] at hε
    rw [(v.2 hD).1,r.one_row m.source_rows 0 (fun n hn b ↦ by rw [hu,ite_eq_right hn]),
      hu,hu,ite_eq_left rfl,ite_eq_left rfl,
      removed_alternating hd hf hk hD hε m (show (1:ℂ)*1 = 1 by simp),
      removed_alternating hd hf hk hD hε m (show (-1:ℂ)*(-1) = 1 by simp)]
    simp
  have ht : C.d = ordinaryGrade (ordinary .D) := by
    rw [hd.d_eq,neg_inj] at hD
    exact hD
  exact survives_bd r (v.cStar hD) hd hf hk hD (by decide)
    (deleted_cancellation r hd hf hx hy h (ha.toAdmissible (.inl rfl)) ht hD)

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
