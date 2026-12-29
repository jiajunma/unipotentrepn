import CombUnipotent.Orbit.ParabolicProjection

/-!
# Maximal leading maps are precisely those admitting a sharp corner

In the large range use transitivity and an existing sharp block.
In the small range realize the prescribed residual in the fixed slice.
The two arguments apply to real and quaternionic structures.
-/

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

variable {S : W →ₗ[ℂ] V} {o : Bool} {l : ℕ}

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] in
theorem MaxLeading.of_agree (h : MaxLeading o C N A)
    (he : ∀ v ∈ ker N, A v = A' v) : MaxLeading o C N A' := by
  have hk : ker N ⊓ ker A = ker N ⊓ ker A' := by
    ext x
    simp only [Submodule.mem_inf,mem_ker]
    exact and_congr_right fun hx ↦ by rw [he x hx]
  rcases h with h|⟨hm,hd,hr⟩
  · exact Or.inl (hk.symm.trans h)
  refine Or.inr ⟨top_unique ?_,Submodule.disjoint_def.mpr ?_,hk ▸ hr⟩
  · intro u _
    obtain ⟨v,hv,rfl⟩ := show u ∈ (ker N).map A by rw [hm]; trivial
    exact ⟨v,hv,(he _ hv).symm⟩
  · intro v hv hx
    exact Submodule.disjoint_def.mp hd v (mem_ker.mpr ((he v hx.1).trans hv)) hx

namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
include Z hs hn

theorem sharp_leading (hx : RealElement H (assemble C D N A T).block)
    (hr : Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block) :
    MaxLeading (orthogonal s) C N A := by
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨B,R,_,hw,hl,hh⟩ := Z.sharp_normal hs hn hx hL hr
  have he := (Z.transverse_iff hs hn (hL.compl.disjoint.mono_right hl) hw.target).mp hw.sharp
  exact he.1.of_agree hh

theorem small_corner (hk : finrank ℂ U < finrank ℂ (ker N))
    (ha : Intertwines C.J Z.left A) (hm : MaxLeading (orthogonal s) C N A) :
    ∃ T, RealElement H (assemble C D N A T).block ∧
      Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block := by
  obtain ⟨L,hL⟩ := hn.slice hs
  have hf := Stable.inter (show Hermitian.Stable C.J (ker N) by simpa using hn.stable_ker 1) ha.ker
  have he : finrank ℂ (ker N) = finrank ℂ U + finrank ℂ (ker N ⊓ ker A : Submodule ℂ V) := by
    rw [hm.dim]; omega
  obtain ⟨B,hB,_,hb,hb',hsur⟩ := Z.choose_map hs hn hL hf inf_le_left he.le
  obtain ⟨_,hd,hr⟩ := (maxLeading_small hk).mp hm
  have hd' : Disjoint (ker B) (radical C.B (ker N)) := by
    apply Submodule.disjoint_def.mpr
    intro v hv hw
    have hx : v ∈ ker N ⊓ ker A := by rw [← hb]; exact ⟨hw.1,hv⟩
    exact Submodule.disjoint_def.mp hd _ hx.2 hw
  have hu : (assemble C D N B 0).Representative C D (orthogonal s) :=
    ⟨Z.compatible hn.skew (by simp),hs.sign,hL.compl.disjoint.mono_right hb',
      Or.inr ⟨hsur he,hd',show RegularForm (orthogonal s) C.B (ker N ⊓ ker B) by rwa [hb],rfl⟩⟩
  have hg : Conjugate C C N N (LinearEquiv.refl ℂ V) := ⟨Preserves.refl C,fun _ ↦ rfl⟩
  obtain ⟨T,ht⟩ := Z.move_leading hs hn hB ha hg (by rw [hb]; exact Submodule.map_id _) 0
  exact ⟨T,ht.real (Z.real_leading hn hB),hu.sharp.mono fun i ↦ (ht.ranks i).le⟩

variable (he : N^l = 0) (hk : 0 < finrank ℂ U)
    (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
include he hk hb

theorem has_corner (ha : Intertwines C.J Z.left A) (hm : MaxLeading (orthogonal s) C N A) :
    ∃ T, RealElement H (assemble C D N A T).block ∧
      Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block := by
  rcases le_or_gt (finrank ℂ (ker N)) (finrank ℂ U) with h|h
  · obtain ⟨_,⟨hx,B,R,rfl⟩,hr⟩ := Z.fibre_exists hs hn he hk hb
    have ht := Z.transitive hs hn h (Z.raw hx).1 (Z.sharp_leading hs hn hx hr) ha hm
    obtain ⟨g,hg,hg'⟩ := (Z.leading_iff hs hn (Z.raw hx).1 ha).mp ht
    obtain ⟨T,hT⟩ := Z.move_leading hs hn (Z.raw hx).1 ha hg hg' R
    exact ⟨T,hT.real hx,hr.mono (fun i ↦ (hT.ranks i).le)⟩
  · exact Z.small_corner hs hn h ha hm

end WittData
end BMSZ.Orbit.Parabolic
