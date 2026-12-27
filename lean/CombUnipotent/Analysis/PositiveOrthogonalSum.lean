import CombUnipotent.Analysis.PositiveMotion

/-! # Orthogonal sums of defining spaces for a single common source -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg RootDensity

/-- In the reversed first pair, the opposite form gives the required signature. -/
def oppositeSignature (x : Signature) : Signature where
  kind := x.kind
  p := x.q
  q := x.p
  valid := by
    have h := x.valid
    cases e : x.kind <;> rw [e] at h <;> simp only [Valid] at h ⊢ <;> omega

theorem oppositeSignature_dim (x : Signature) : (oppositeSignature x).dim = x.dim :=
  Nat.add_comm _ _

variable {G H X Y : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
  {l b c : ℕ} {O : Oscillator (H × G) l} {B : Oscillator (G × X) b} {C : Oscillator (Y × G) c}
  {s a x y : Signature} {v : H → Coord s.rank} {t : G → Coord a.rank}
  {r : X → Coord (oppositeSignature x).rank} {u : Y → Coord y.rank}
  {S : Defining s v} {D : Defining a t}
  {X₀ : Defining (oppositeSignature x) r} {Y₀ : Defining y u}

def DualPair.residualChart (V : DualPair D X₀ B) (hx : x.kind.mult = a.kind.mult) :
    OscillatorChart (CompactFrame.K b) b (swap B).second.coeff x.kind.mult a.dim x.dim t
      (fun _ ↦ (0 : Coord 0)) := by
  have h : a.copies = (oppositeSignature x).copies := by
    have h' : (a.copies : ℝ) = ((oppositeSignature x).copies : ℝ) := by
      rw [a.copies_eq,(oppositeSignature x).copies_eq]
      exact hx.symm
    exact_mod_cast h'
  have d := (V.equalFrames h).chart
  rw [weights_dim a,h,weights_dim (oppositeSignature x),(oppositeSignature x).copies_eq,
    oppositeSignature_dim] at d
  refine ⟨d.op,d.cont,d.u,d.v,?_⟩
  intro g y z
  obtain ⟨w,p,k,j,hw,hz,hv⟩ := d.model (g,1) y z
  refine ⟨w,p,k,j,?_,hz,hv⟩
  rw [hw]
  change weightSum x.kind.mult a.dim x.dim (t g) (r 1) = _
  rw [X₀.data.identity]
  apply neg_injective
  apply (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
  rw [weightSum_joint,weightSum_joint]
  simp [Analysis.joint,mass,mixed,abs_nonneg]

theorem DualPair.splitSource (T : DualPair S D O) (V : DualPair D X₀ B)
    (W : DualPair Y₀ D C) (d : OrthogonalSum S.space X₀.space Y₀.space) :
    ∃ χ : UnitaryCharacter G, Nonempty
      (Oscillator.Restriction O ((swap B).second.phase χ) C.second) := by
  let A := Kernel.standard (d.dimension _ _ _ V.basis W.basis T.basis)
  obtain ⟨k,hk⟩ := OrthogonalSum.rotation A d _ _ _ V.basis W.basis T.basis
  apply Oscillator.restriction_of_motion A (OrthogonalSum.rotate k)
  have he : d.Diagonal (S.data.rep 1) (X₀.data.rep 1) (Y₀.data.rep 1) := by
    rw [map_one,map_one,map_one]
    exact fun _ ↦ rfl
  exact fun g ↦ OrthogonalSum.motion A d _ _ _ V.basis W.basis T.basis k hk
    V.implements W.implements T.implements he g

end BMSZ.Analysis.Symplectic
