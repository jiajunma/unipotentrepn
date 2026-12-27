import CombUnipotent.Analysis.SphericalRootsLine

/-! # The exceptional plane requires no additional geometry -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {B K M L : Subgroup G} (C : Triangular.Chart B (w o)) (D : ANCoordinates B K)

def line (hr : R.rank = 1) [IsEmpty (Fin n)] : Line K :=
  let i : Fin R.rank := ⟨0,by omega⟩
  { t := fun x ↦ C.H (D.β x) i
    cont := (continuous_apply i).comp (C.H_cont.comp D.cont_β)
    a := fun r ↦ axis C (fun _ ↦ r)
    continuous := (axis_cont C).comp (continuous_pi fun _ ↦ continuous_id')
    unit := congrArg Subtype.val C.one
    shift := by
      intro r x
      change C.H (D.β ((C.axis (fun _ ↦ r) : G) * x)) i = _
      conv_lhs => rw [← D.reconstruct x,← mul_assoc,← Subgroup.coe_mul,D.read_β,
        C.H_mul,C.H_axis,Pi.add_apply]
    read := by
      intro r k
      change C.H (D.β ((C.axis (fun _ ↦ r) : G) * k)) i = _
      rw [D.read_β,C.H_axis]
    cover := by
      intro x
      have ht : (fun _ : Fin R.rank ↦ C.H (D.β x) i) = C.H (D.β x) := by
        ext j
        rw [show i = j by ext; omega]
      refine ⟨D.κ x,?_⟩
      have hb : C.axis (C.H (D.β x)) = D.β x := by
        exact (congrArg C.split (show (C.H (D.β x),0) = C.split.symm (D.β x) from
          Prod.ext rfl (Subsingleton.elim _ _))).trans (C.split.apply_symm_apply _)
      rw [ht,axis,hb,D.reconstruct] }

theorem no_roots (R : Signature) (hk : R.kind = .D) (hp : R.p = 1) (hq : R.q = 1) :
    R.rank = 1 ∧ IsEmpty R.Positive := by
  have hr : R.rank = 1 := by simp [Signature.rank,hk,hp,hq]
  have hs : R.short = 0 := by simp [Signature.short,hk,hp,hq]
  have hl : R.long = 0 := by simp [Signature.long,hk]
  refine ⟨hr,⟨?_⟩⟩
  rintro ⟨i,(⟨j,_⟩|u|u)⟩
  · have hj := Finset.mem_Ioi.mp j.property
    have hh := (j : Fin R.rank).isLt
    omega
  · exact Nat.ne_of_lt (Fin.pos u) hs.symm
  · exact Nat.ne_of_lt (Fin.pos u) hl.symm

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace B] [CompactSpace K] (dg : Measure G) [dg.IsHaarMeasure]

include C D in
omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace B] in
theorem plane : PlaneGeometry R dg := by
  intro hk hp hq
  obtain ⟨hr,hi⟩ := no_roots R hk hp hq
  have : IsEmpty (Fin n) := ⟨fun j ↦ isEmptyElim (o j)⟩
  exact ⟨((line C D hr).axial dg).toLength dg⟩

namespace Coordinates
variable (P : Coordinates R B K M L n z)

include P in
theorem edge : PlaneGeometry R dg := plane P.chart P.D dg

end Coordinates
end BMSZ.Analysis.Positive.ClassicalRoots
