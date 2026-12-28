import CombUnipotent.Analysis.IntegralFockDualAxis
import CombUnipotent.Analysis.IntegralTenSingle

/-! # Two independent Cartan rotations on an arbitrary real line -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open CompactFrame
variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)

/-- A pointwise choice of the two rotations. No reflection of the
one-parameter subgroup is needed. -/
def Diagonal (T : Implementer l) : Prop :=
  ∃ w : Coord l, (∀ i, 0 ≤ w i) ∧
    ‖Heisenberg.pairing (T.op (Vacuum.vector l)) (Vacuum.vector l)‖ =
      ∏ i, RankOne.overlap (w i) ∧
    ∃ j k : K l, ∀ a, ((oscillator l).atPoint j).sym (T.sym a) =
      Heisenberg.diagonal w (((oscillator l).atPoint k).sym a)

open Analysis.RootDensity
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {s a : Signature} {u : G → Coord s.rank} {r : H → Coord a.rank}
    {X : Defining s u} {Y : Defining a r} {Ω : Heisenberg.Oscillator (G × H) l}

theorem rotations (b : DualPair X Y Ω) (h : a.kind = s.kind.dual) (z : G × H) :
    Diagonal (Ω.atPoint z) := by
  let F := ((b.frames h).frames z).some
  obtain ⟨ζ,hζ,he⟩ := F.vacuum (b.frames h).unitary
  refine ⟨F.w,F.pair.nonneg,?_,F.j,F.k,F.split⟩
  rw [he.abs hζ,← Vacuum.spectral_product F.pair F.sa F.sb.dual]

theorem stretch {t : ℝ} {w : Coord l} {j k : K l} {M : ℝ}
    (ht : ∀ x : Phase l, ‖D.act (P.phase t) x - x‖ ≤ M * ‖x‖)
    (h : ∀ a, ((oscillator l).atPoint j).sym ((P.move t).sym a) =
      Heisenberg.diagonal w (((oscillator l).atPoint k).sym a)) (i : Fin l) :
    Real.exp (w i) - 1 ≤ M := by
  let y : Phase l := EuclideanSpace.single (i,true) 1
  let x := (U k).symm y
  have hy : ‖x‖ = 1 := by simp [x,y]
  have he := h (Symplectic.point x 0)
  rw [P.cover,oscillator_point,oscillator_point,show U k x = y from (U k).apply_symm_apply y] at he
  have hv := congrArg (fun a : Point l ↦ a.q i) he
  change U j (D.act (P.phase t) x) (i,true) =
    Real.exp (-(-w) i) * y (i,true) at hv
  simp [y] at hv
  have hn := PiLp.norm_apply_le (U j (D.act (P.phase t) x)) (i,true)
  rw [hv,Real.norm_of_nonneg (Real.exp_pos _).le,LinearIsometryEquiv.norm_map] at hn
  have hh := ht x
  rw [hy,mul_one] at hh
  linarith [norm_sub_norm_le (D.act (P.phase t) x) x]

end BMSZ.Theory.GoodOscillator
