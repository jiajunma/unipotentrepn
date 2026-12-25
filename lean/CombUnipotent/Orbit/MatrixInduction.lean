import CombUnipotent.Orbit.ResidualConstruction

/-!
# The matrix calculation for Proposition 9.5

Take the representative locus of Appendix A with any fixed choice of
(A.7). Its signed support and actual relative centralizer indices
determine a unique integral cycle. The result is the map of §9.6.
-/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap Analysis SYD

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {N : Module.End ℂ V} {s : Kind} {l : ℕ} {L : Submodule ℂ V}
  {H : ClassicalSpace (U × V × W)} {v : Point}

theorem RealizesIn.mem (hr : RealizesIn C D H N s l L v) (hs : RowType C s 0)
    (hn : RealElement C N) (he : N^l = 0) (hk : 0 < finrank ℂ U) :
    v ∈ (inductionMap s (finrank ℂ U) (basis (hn.read l))).support := by
  obtain ⟨A,T,h,_,rfl⟩ := hr
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := h.induction hs he hk
  rw [inductionMap_basis]
  exact SYD.mem_support.mpr ⟨z,hz,hz'.symm⟩

/-- Definition A.2 in signed coordinates on the representative locus.
This definition contains neither the row operations nor a predicted index. -/
structure MatrixCycle (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) (s : Kind) (l : ℕ)
    (L : Submodule ℂ V) (m : Cycle) : Prop where
  support : ∀ v, v ∈ m.support ↔ RealizesIn C D H N s l L v
  index : ∀ (A : V →ₗ[ℂ] U) (T : W →ₗ[ℂ] U)
    (h : (assemble C D N A T).WittBlock C D (orthogonal s) H),
    range (offDiagonal C D A) ≤ L →
    m (point (h.target.read (l+2))) =
      orbitIndex H (assemble C D N A T).block (axis U V W)

namespace WittData
variable (Z : WittData C D H)
include Z

theorem permitted (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U) :
    Permitted s (finrank ℂ U) (hn.read l) := by
  rw [dim_radical_ker hn.skew (hn.read_columns he),second_cols] at hb
  refine ⟨hn.read_typed hs l,hk,hb,?_⟩
  intro hq
  rw [← dim_axis (V := V) (W := W)]
  refine stable_even (C := H) (by rw [Z.symmetry,Z.dot,hs.square,ite_eq_left hq]) ?_
  intro x hx
  rw [mem_axis,Z.action,mem_axis.mp hx]
  simp

theorem support_iff (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
    (hL : Slice C N L) :
    v ∈ (inductionMap s (finrank ℂ U) (basis (hn.read l))).support ↔
      RealizesIn C D H N s l L v := by
  refine ⟨?_,fun hr ↦ hr.mem hs hn he hk⟩
  rw [inductionMap_basis,SYD.mem_support]
  rintro ⟨z,hz,rfl⟩
  have hp := Z.permitted hs hn he hk hb
  by_cases hu : rows (hn.read l) ≤ finrank ℂ U
  · exact Z.large_in hs hn he hp hz hu hL
  · exact Z.small_in hs hn he hp hz hu hL

theorem independent (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
    (hL : Slice C N L) :
    RealizesIn C D H N s l L v ↔ Realizes C D H N s l v := by
  constructor
  · rintro ⟨A,T,h,_,rfl⟩
    exact ⟨A,T,h,le_top,rfl⟩
  · intro h
    exact (Z.support_iff hs hn he hk hb hL).mp (h.mem hs hn he hk)

/-- Support and index together, for an arbitrary source matrix and
an arbitrary fixed complement, under precisely the dimension bound (A.6). -/
theorem matrix_cycle (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
    (hL : Slice C N L) {m : Cycle} :
    MatrixCycle C D H N s l L m ↔ m = inductionMap s (finrank ℂ U) (basis (hn.read l)) := by
  constructor
  · intro h
    ext v
    by_cases hv : RealizesIn C D H N s l L v
    · obtain ⟨A,T,g,hl,rfl⟩ := hv
      exact (h.index A T g hl).trans (g.induction_index hs he hk).symm
    · rw [Finsupp.notMem_support_iff.mp (mt (h.support v).mp hv),
        Finsupp.notMem_support_iff.mp (mt (Z.support_iff hs hn he hk hb hL).mp hv)]
  · rintro rfl
    exact ⟨fun _ ↦ Z.support_iff hs hn he hk hb hL,fun _ _ g _ ↦ g.induction_index hs he hk⟩

/-- The linear step of (9.38). The hypotheses identify the source
wavefront terms with matrices and give the geometric representative
description of their individual induced sets. The outer sum is Theorem A.3. -/
theorem eq_938 (hs : RowType C s 0) (hk : 0 < finrank ℂ U) (m : Cycle) (w : Point → Cycle)
    (h : ∀ v ∈ m.support, ∃ (N : Module.End ℂ V) (hn : RealElement C N) (l : ℕ)
      (L : Submodule ℂ V), N^l = 0 ∧ point (hn.read l) = v ∧
      finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U ∧ Slice C N L ∧
      MatrixCycle C D H N s l L (w v)) :
    (∑ v ∈ m.support, m v • w v) = inductionMap s (finrank ℂ U) m := by
  ext p
  rw [map_expansion,sum_apply]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨N,hn,l,L,he,rfl,hb,hL,hw⟩ := h v hv
  rw [(Z.matrix_cycle hs hn he hk hb hL).mp hw,_root_.smul_apply,smul_eq_mul]
  rfl

end WittData
end BMSZ.Orbit.Parabolic
