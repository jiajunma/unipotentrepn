import CombUnipotent.Analysis.IntegralLeviExtract

/-! # A simultaneous eigenbasis and the full algebraic fibre action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


theorem System.basis [Fintype ι] {w : ι → Y → Y} (h : System w) :
    ∃ B : Module.Basis (Fin (finrank ℂ Y)) ℂ Y, ∀ i j, ∃ c : ℂ, w j (B i) = c • B i := by
  let S := {x : Y | ∀ j, ∃ c : ℂ, w j x = c • x}
  have hs (A : Finset ι) (B : Finset ι) (he : A ∪ B = Finset.univ) (ε : ι → Bool) :
      space w B ε ≤ Submodule.span ℂ S := by
    induction A using Finset.induction_on generalizing B ε with
    | empty =>
      rw [Finset.empty_union] at he
      intro x hx
      apply Submodule.subset_span
      intro j
      exact ⟨_,h.mem.mp hx j (by rw [he];exact Finset.mem_univ _)⟩
    | insert i A hi ih =>
      rw [Finset.insert_union,← Finset.union_insert] at he
      by_cases ht : i ∈ B
      · rw [Finset.insert_eq_of_mem ht] at he
        exact ih _ he _
      rw [← h.split_sup ht ε]
      exact sup_le (ih _ he _) (ih _ he _)
  have htop : ⊤ ≤ Submodule.span ℂ S := fun _ _ ↦
    hs Finset.univ ∅ (by simp) (fun _ ↦ true) (h.mem.mpr (by simp))
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℂ S
  have hu : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : b → Y)) := by
    rwa [Subtype.range_val,he]
  let B := Module.Basis.mk hi hu
  refine ⟨B.reindex (B.indexEquiv (Module.finBasis ℂ Y)),fun i j ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  unfold B
  rw [Module.Basis.mk_apply]
  exact hb (Subtype.prop _) j

variable {k : Kind} {η : G →* ℂ} {M : Type u} [AddCommGroup M] [Module (Poly V) M]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u} (T : RowTests s x)

omit [FiniteDimensional ℂ V]

theorem full_action (ha : d.Algebraic) (had : FibreAdmissible d x) :
    ∃ R : AdmissibleSpace s x (Fibre M x), ∀ i, ∀ h : Central C x (s.rep i),
      R.rep ⟨s.rep i,s.compact i,h⟩ = s.vacuum i • d.fibre (inverse_fixes h) := by
  let π : M →ₗ[ℂ] Fibre M x := (multiple M (point x).asIdeal).mkQ.restrictScalars ℂ
  have ho : Function.Surjective π := (multiple M (point x).asIdeal).mkQ_surjective
  choose t ht using fun g : isotropy C x ↦ s.onto g.val g.prop.1
  have hc (g) : Central C x (s.rep (t g)) := by rw [ht];exact g.prop.2
  let F (g) := s.vacuum (t g) • d.fibre (inverse_fixes (hc g))
  have hF (g) (i : G) (h : s.rep i = g.val) (m : M) : F g (π m) = π (d.twist i m) := by
    obtain ⟨P,_,hP⟩ := ha m
    have eq : d.twist i m = d.twist (t g) m := by rw [← hP,← hP,h,ht]
    rw [eq,Compatible.twist_apply,map_smul]
    rfl
  let f : isotropy C x →* Module.End ℂ (Fibre M x) :=
    { toFun := F
      map_one' := by
        apply LinearMap.ext
        intro y
        obtain ⟨m,rfl⟩ := ho y
        rw [hF _ 1 (map_one _),map_one]
        rfl
      map_mul' := by
        intro g j
        apply LinearMap.ext
        intro y
        obtain ⟨m,rfl⟩ := ho y
        rw [mul_apply_eq_comp,hF j _ (ht j),hF g _ (ht g),hF _ (t g*t j)
          (by rw [map_mul,ht,ht];rfl),map_mul]
        rfl }
  have he (i) (h : Central C x (s.rep i)) : f ⟨s.rep i,s.compact i,h⟩ =
      s.vacuum i • d.fibre (inverse_fixes h) := by
    apply LinearMap.ext
    intro y
    obtain ⟨m,rfl⟩ := ho y
    change F _ _ = _
    rw [hF _ i rfl,Compatible.twist_apply,map_smul]
    rfl
  refine ⟨⟨f,?_,?_⟩,he⟩
  · intro y φ
    obtain ⟨m,rfl⟩ := ho y
    obtain ⟨P,hP,h₀⟩ := ha m
    obtain ⟨q,hq⟩ := hP.profile (φ ∘ₗ π)
    refine ⟨q,fun g ↦ ?_⟩
    change φ (F g (π m)) = _
    rw [hF g _ (ht g),← h₀,ht]
    exact (hq _).symm
  intro p hp k hk y φ
  have hh (z : ℂ) : ((s.vacuum (k z))⁻¹ ^ 2) •
      (f ⟨s.rep (k z),s.compact _,hk.central z⟩)^2 = (d.fibre (inverse_fixes (hk.central z)))^2 := by
    rw [he _ (hk.central z),smul_pow,smul_smul,← mul_pow,inv_mul_cancel₀ (char_nonzero _ _),
      one_pow,one_smul]
  simp_rw [hh]
  rw [LinearMap.smul_apply,one_apply_eq_self,map_smul,smul_eq_mul]
  exact had p hp k hk y φ

end BMSZ.Analysis.SectionTen.Moment.Cycle
