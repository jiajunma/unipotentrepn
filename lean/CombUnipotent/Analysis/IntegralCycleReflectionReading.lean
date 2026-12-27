import CombUnipotent.Analysis.IntegralCycleReflectionRows

/-! # The selected comparison needs only the primitive weak rank formula -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Graded BMSZ.Orbit.MYD OrbitFibre OrbitFibre.Polarized _root_.ILS
open BMSZ.Cayley.KS
open scoped Fibres

variable {V M : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {ys : DualPart} (O : OrbitRanks V ys)

theorem extend_weak {r n : ℕ} (hr : power M O.ideal r = ⊥) (hn : r ≤ n) :
    O.weak M r = O.weak M n := by
  unfold OrbitRanks.weak
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (Finsupp.single j)
  refine Finset.sum_subset (f := fun k ↦
    (finrank ℂ (Fibre (Layer M O.ideal k) (O.matrix j)) : ℤ)) (Finset.range_mono hn) ?_
  intro k _ hk
  have h : r ≤ k := le_of_not_gt (fun e ↦ hk (Finset.mem_range.mpr e))
  have hp : power M O.ideal k = ⊥ := by
    apply le_bot_iff.mp
    exact le_trans (antitone_nat_of_succ_le (power_le M O.ideal) h) hr.le
  rw [fibre_rank M (O.vanish j hj),hp]
  rw [Module.finrank_zero_of_subsingleton,Int.natCast_zero]

theorem reads_unique {v w : SYD.Cycle} (hv : O.reads M v) (hw : O.reads M w) : v = w := by
  obtain ⟨r,hr,_,rfl⟩ := hv
  obtain ⟨n,hn,_,rfl⟩ := hw
  exact (extend_weak O hr (le_max_left r n)).trans (extend_weak O hn (le_max_right r n)).symm

variable {S : Stage} (a : S.toClassicalGroup.CoverData)

/-- The rank clause of the primitive interpretation, specialized to the
native paths and signed representatives of the orbit. -/
def RankFormula (ys : DualPart) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle}, S.cycles.has t v →
    ∀ F : Layers S.V X, Layers.Good (S.native.paths a.finite) S.native.K.subtype t F →
      (orbitRanks S.space ys).reads F.Gr (MYD.forget v)

theorem rank_primitive
    (h : Primitive S.cycles S.dirs S.native.K.subtype S.center.incl (S.center.character S.rows)
      S.ideal (S.native.paths a.finite) (orbitRanks S.space ys)) :
    RankFormula a ys := fun ht F f ↦ h.read ht F f

variable {H : Type} [Group H] {s : PolarOrbit.Cover H S.space}
  (J : Indexed s (orbitRanks S.space ys)) {ρ : S.native.K → H} (hρ : Covers s ρ)
  {η : H →* ℂ} (hn : Normal s η)
  {D E : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {u : S.G →* (D →L[ℂ] D)} {v : S.G →* (E →L[ℂ] E)} {w : MarkedCycle}

theorem read_compared (r : RankFormula a ys)
    (h : compared J hρ (S.native.paths a.finite) hn u v w)
    (hu : S.cycles.has u w) : Stabilizer.admits J hρ (S.native.paths a.finite) η v w := by
  obtain ⟨F,f,L,g,Z,Y,hf,hy,hb⟩ := h
  have he := reads_unique _ (reads J hρ hf) (r hu F f)
  have he' : (associated J hρ).value g.compact = Y :=
    (hb.1.agree (he.trans hb.2.2.2.2.symm)).2.1
  exact ⟨L,g,he'.symm ▸ hy⟩

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

theorem rank_assignment {ρ : S.native.K →* H} (m : RealMatrix s ρ)
    (r : S.cycles = stageCycles S (S.native.paths a.finite)
      ((J.reduced hn).associated m.covers))
    (e : DirectionLaw S (S.native.paths a.finite) s ρ) :
    RankFormula a ys := by
  intro X _ _ _ t v hv F f
  obtain ⟨hs,hv⟩ := (stage_read r t v).mp hv
  have := hv.1.group
  have := hv.1.poly
  have := hv.1.separated
  exact weak_read f m (S.native.paths_linear a.finite) (e t hs) (J.forgets hn) hv

theorem rank_scalar (χ : S.native.K →* ℂ) (hc : Continuous χ)
    (η : S.space.complexK →* ℂ)
    (r : S.cycles = assigned S a.finite (orbitRanks_placed S.space ys) χ hc η)
    (e : DirectionLaw S (S.native.paths a.finite) (scalarCover S) (realLift S χ)) :
    RankFormula a ys :=
  rank_assignment a ((orbitRanks_placed S.space ys).index (scalarCover S))
    (PolynomialImage.normal S η) (real_matrix S χ hc) r e

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
