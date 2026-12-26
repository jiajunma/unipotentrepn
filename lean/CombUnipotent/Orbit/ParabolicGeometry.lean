import CombUnipotent.Orbit.RealParabolic

/-! # The open orbits of Definition A.1 for a classical parabolic -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}
  {X Y R : Module.End ℂ (U × V × W)} {M : Set (Module.End ℂ V)}
  {N' : Module.End ℂ V} {l : ℕ} {xs : DualPart}
open SYD

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem family_real (hm : ∀ N' ∈ M, RealOrbit C N N') (hn : RealElement C N) (he : N^l = 0)
    (hx : X ∈ family C D H M) : RealElement H X ∧ X^(l+2) = 0 := by
  obtain ⟨N',hN',hx,A,T,rfl⟩ := hx
  obtain ⟨_,he',_⟩ := same_source (hm _ hN') hn he
  exact ⟨hx,WittBlock.nilpotence_bound he'⟩

namespace WittData
variable (Z : WittData C D H)

section
variable (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
  (hm : ∀ N' ∈ M, RealOrbit C N N')
  (hc : HasColumns N xs)
include Z hs hn he hm hc

theorem family_rigid (hr : HasColumns R (induceComplex s (finrank ℂ U) xs))
    (hx : X ∈ family C D H M) (hh : ∀ i, powerRank R i ≤ powerRank X i) :
    ∀ i, powerRank R i = powerRank X i := by
  obtain ⟨N',hN',hf⟩ := hx
  obtain ⟨hn',_,_⟩ := same_source (hm _ hN') hn he
  have hc' : HasColumns N' xs := fun i ↦ ((hm _ hN').ranks i).symm.trans (hc i)
  have hg := (Z.fibre_shape hs hn' hc' hf).mp ((Sharp.of_columns hc' hr).mono hh)
  exact fun i ↦ (hr i).trans (hg i).symm

variable (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
include hk hb

theorem family_dense (hr : HasColumns R (induceComplex s (finrank ℂ U) xs)) :
    Euclidean.DenseIn (family C D H M)
      {X | X ∈ family C D H M ∧ ∀ i, powerRank R i ≤ powerRank X i} := by
  refine Euclidean.dense_ranks hr.nilpotent ?_
  rintro Y ⟨N',hN',hf⟩
  obtain ⟨hn',he',_⟩ := same_source (hm _ hN') hn he
  have hc' : HasColumns N' xs := fun i ↦ ((hm _ hN').ranks i).symm.trans (hc i)
  obtain ⟨X,hx,hr'⟩ := Z.fibre_exists hs hn' he' hk ((same_bound (hm _ hN') hn he).le.trans hb)
  have hg := (Z.fibre_shape hs hn' hc' hx).mp hr'
  exact ⟨X,fun i ↦ ((hr i).trans (hg i).symm).le,fun t ↦ ⟨N',hN',fibre_line hf hx t⟩⟩

theorem family_bound (hx : X ∈ family C D H M) (i : ℕ) :
    powerRank X i ≤ ((induceComplex s (finrank ℂ U) xs).drop i).sum := by
  obtain ⟨R,hr,hs'⟩ := Z.fibre_exists hs hn he hk hb
  have hc' := (Z.fibre_shape hs hn hc hr).mp hs'
  rw [← hc' i]
  exact Euclidean.rank_upper hx ⟨_,(family_real hm hn he hx).2⟩
    (Z.family_dense hs hn he hm hc hk hb hc') (fun _ ↦ Z.family_rigid hs hn he hm hc hc') i

/-- An orbit is relatively open and nonempty exactly when it meets
the parabolic family and has the three-column collapse shape. -/
theorem family_open_iff :
    OpenOrbit H X (family C D H M) ↔
      (∃ Y ∈ family C D H M, RealOrbit H X Y) ∧
      HasColumns X (induceComplex s (finrank ℂ U) xs) := by
  obtain ⟨R,hr,hs'⟩ := Z.fibre_exists hs hn he hk hb
  have hc' := (Z.fibre_shape hs hn hc hr).mp hs'
  rw [Euclidean.open_orbit_iff (X := R) (fun Y hy ↦
    ⟨(family_real hm hn he hy).1,_,(family_real hm hn he hy).2⟩)
    (Z.family_dense hs hn he hm hc hk hb hc') (fun _ ↦ Z.family_rigid hs hn he hm hc hc')]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ (h i).symm.trans (hc' i),
    fun h i ↦ (hc' i).trans (h i).symm⟩

end
end WittData
end BMSZ.Orbit.Parabolic
