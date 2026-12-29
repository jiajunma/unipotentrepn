import CombUnipotent.Orbit.ParabolicPermitted

/-! # Removing the corner over a transverse maximal entry in the small range -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {S S' : W →ₗ[ℂ] V} {F G L : Submodule ℂ V} {l : ℕ}

variable {P : Submodule ℂ (KernelQuotient C N)}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  (hu : finrank ℂ U < finrank ℂ (ker N)) (R : Reduction C N)

variable (p : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U))

include Z hs hn hu

theorem small_witt (hd : Disjoint (range N) (range S)) (hm : Z.IsMaximal N s S) :
    (assemble C D N (Z.adjointEquiv.symm S) 0).WittBlock C D (orthogonal s) H := by
  obtain ⟨ha,hk,hr⟩ := (maxLeading_small hu).mp hm.2
  have hd' : Disjoint (range N) (range (offDiagonal C D (Z.adjointEquiv.symm S))) := by
    rwa [Z.adjoint_inverse]
  exact Z.realize hn (Z.adjoint_real hs hm.1) (by intro x; simp)
    ⟨Z.compatible hn.skew (by simp),hs.sign,hd',Or.inr ⟨ha,hk,hr,rfl⟩⟩

theorem small_index (hd : Disjoint (range N) (range S)) (hm : Z.IsMaximal N s S) :
    orbitIndex H (Z.sectionAt N 0 S) (axis U V W) =
      if H.ε = -1 ∧ Odd (finrank ℂ (ker N) - finrank ℂ U) then 2 else 1 := by
  have hw := Z.small_witt hs hn hu hd hm
  refine (hw.toRealBlock.prop_A_7_b hu).trans ?_
  change (if orthogonal s then 1 else 1 + (finrank ℂ (ker N) - finrank ℂ U) % 2) = _
  rw [Z.symmetry,hs.sign]
  cases orthogonal s
  · simp [Nat.odd_iff]
    split_ifs <;> omega
  · norm_num

/-- The first corner need not be zero and its leading entry need not be in the slice. -/
theorem zero_corner_iff (hd : Disjoint (range N) (range S)) (hm : Z.IsMaximal N s S)
    (hx : RealElement H (assemble C D N A T).block) :
    RealOrbit H (assemble C D N A T).block (Z.sectionAt N 0 S) ↔
      LeadingOrbit C D H N A (Z.adjointEquiv.symm S) := by
  have hw := Z.small_witt hs hn hu hd hm
  have hy := hw.target
  constructor
  · intro h
    have hr := hw.sharp.mono fun i ↦ (h.symm.ranks i).le
    have ho := (Z.sharp_over_iff hs hn hx hy hr).mpr h
    exact ⟨T,0,hx,hy,(Z.over_iff_same ⟨hx,A,T,rfl⟩ ⟨hy,_,0,rfl⟩).mp ho⟩
  · intro h
    have ha := (Z.raw hx).1
    have hb := Z.adjoint_real hs hm.1
    obtain ⟨g,hg,hf⟩ := (Z.leading_iff hs hn ha hb).mp h
    obtain ⟨B,ho⟩ := Z.move_leading hs hn ha hb hg hf T
    have hz := ho.real hx
    obtain ⟨e,he,_⟩ := ho
    have hd' : Disjoint (range N) (range (offDiagonal C D (Z.adjointEquiv.symm S))) := by
      rwa [Z.adjoint_inverse]
    refine RealOrbit.trans ⟨e,he⟩ (Z.extension_independent hs hn hd' hz hy ?_)
    have hk : ker (offDiagonal C D (Z.adjointEquiv.symm S)) = ⊥ :=
      hw.toCompatible.ker_zero_of_onto ((maxLeading_small hu).mp hm.2).1
    intro w hw' z _
    rw [hk] at hw'
    simp [show w = 0 from hw']

end WittData
end BMSZ.Orbit.Parabolic
