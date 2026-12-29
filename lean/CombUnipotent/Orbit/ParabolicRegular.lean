import CombUnipotent.Orbit.ParabolicTransport

/-!
# The regular slice in Appendix A

For a transverse leading block, the three rank thresholds are equivalent
to the maximal leading condition and regularity on its kernel. The corner
need not yet be extended by zero.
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

variable {o : Bool}

/-- The maximal leading condition in A.4 in the adjoint coordinates
$A=-S^*$. The dimensions in the two cases follow by rank-nullity. -/
def MaxLeading (o : Bool) (C : ClassicalSpace V) (N : Module.End ℂ V) (A : V →ₗ[ℂ] U) :=
  ker N ⊓ ker A = ⊥ ∨ ((ker N).map A = ⊤ ∧
    Disjoint (ker A) (radical C.B (ker N)) ∧ RegularForm o C.B (ker N ⊓ ker A))

omit [FiniteDimensional ℂ W] in
theorem regular_congr {K : Submodule ℂ W} {B B' : LinearMap.BilinForm ℂ W}
    (he : ∀ w ∈ K, ∀ z ∈ K, B w z = B' w z) :
    RegularForm o B K ↔ RegularForm o B' K := by
  have hh : B.restrict K = B'.restrict K := by
    ext x y
    exact he x x.prop y y.prop
  have hr : radical B K = radical B' K := by
    ext x
    simp only [radical,Submodule.mem_inf,BilinForm.mem_orthogonal_iff]
    apply and_congr_right
    intro hx
    exact forall_congr' fun y ↦ forall_congr' fun hy ↦ by rw [he y hy x hx]
  rw [RegularForm,RegularForm,hh,hr]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Compatible.ker_zero_of_onto {P : Parabolic U V W} (h : P.Compatible C D)
    (hr : (ker P.N).map P.A = ⊤) : ker P.S = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  apply h.dual
  intro u
  obtain ⟨v,_,rfl⟩ := show u ∈ (ker P.N).map P.A by rw [hr]; trivial
  simpa [mem_ker.mp hw] using h.adjoint v w

theorem Compatible.sharp_iff_extended {P : Parabolic U V W} (h : P.Compatible C D)
    (ho : C.ε = if o then 1 else -1) (hd : Disjoint (range P.N) (range P.S)) (he : P.Extended) :
    Sharp o (finrank ℂ U) P.N P.block ↔
      MaxLeading o C P.N P.A ∧ RegularForm (!o) (P.corner D) (ker P.S) := by
  constructor
  · intro hr
    rcases (h.representative ho hd he hr).branch with ha|hb
    · exact ⟨Or.inl ha.1,ha.2.2⟩
    · refine ⟨Or.inr ⟨hb.1,hb.2.1,hb.2.2.1⟩,?_⟩
      rw [h.ker_zero_of_onto hb.1]
      apply RegularForm.of_bound h.corner_refl
      rw [radical,bot_inf_eq,finrank_bot]
      exact Nat.zero_le _
  · rintro ⟨ha,ht⟩
    refine Representative.sharp (D := D) (C := C) ⟨h,ho,hd,?_⟩
    rcases ha with ha|⟨hb,hc,hd'⟩
    · exact Or.inl ⟨ha,he,ht⟩
    · rw [Extended,h.ker_zero_of_onto hb,bot_sup_eq] at he
      exact Or.inr ⟨hb,hc,hd',ker_eq_top.mp he⟩

namespace WittData
variable (Z : WittData C D H)
include Z

theorem transverse_iff (hs : RowType C s 0) (hn : RealElement C N)
    (hd : Disjoint (range N) (range (offDiagonal C D A)))
    (hx : RealElement H (assemble C D N A T).block) :
    Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block ↔
      MaxLeading (orthogonal s) C N A ∧
        RegularForm (!orthogonal s) (D.comp T) (ker (offDiagonal C D A)) := by
  obtain ⟨T',he,hf,hr⟩ := Z.to_corner hs hn hx hd
  have h := (Z.compatible (A := A) hn.skew (Z.raw (he.real hx)).2.2).sharp_iff_extended
    hs.sign hd hf
  rw [← regular_congr (B := D.comp T') (B' := D.comp T) hr]
  exact (Iff.intro (fun hx ↦ hx.mono (fun i ↦ (he.ranks i).le))
    (fun hy ↦ hy.mono (fun i ↦ (he.ranks i).symm.le))).trans h

end WittData
end BMSZ.Orbit.Parabolic
