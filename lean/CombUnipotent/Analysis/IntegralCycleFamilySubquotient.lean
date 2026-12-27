import CombUnipotent.Analysis.IntegralCycleFamilySeries

/-! # Restriction to stabilizer lines and passage to subquotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open StarExact SquareRoot

variable {S : ClassicalGroup} {xs : DualPart} (a : S.CoverData)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : S.G →* (X →L[ℂ] X)} {r : S.G →* (Y →L[ℂ] Y)}
  {v w : MarkedCycle}

def fullClass (xs : DualPart) (t : S.G →* (X →L[ℂ] X))
    (W : (full (shared S) (orbitRanks S.space xs)).K) :=
  Layers.Computes (S.native.paths a.finite) S.dk S.native.K.subtype
    (associated (index S xs) (shared_covers a)) t W

/-- If the entire stabilizer class lies below a paired class of weak rank
at most one, every surviving fibre receives its actual marking. -/
theorem recover {U W : (full (shared S) (orbitRanks S.space xs)).K}
    (h : (assignment a xs).has t v) (hf : fullClass a xs t U)
    (hp : (W,w) ∈ paired (shared S) (orbitRanks S.space xs) S.sig.kind
      (root S.space S.sig.kind)) (hw : MultiplicityFree w) (hb : U ≤ W) :
    onOrbit a xs t v := by
  obtain ⟨hu,F,f,hf,rfl⟩ := hf
  obtain ⟨hN,⟨n,hh⟩,z,he,d,hd⟩ := valid_iff.mp hf
  rw [← he] at hb
  obtain ⟨hz,hle,_⟩ := below_pair (index S xs) (kind S) (shared_correction S)
    (shared_normal S) (shared_covers a) hd hh hp hb (fun i ↦ hw.weak_le_one i)
  rw [he] at hz hle
  have hv : onOrbit a xs t (((index S xs).reduced (shared_normal S)).associated
      (shared_covers a) |>.value f.compact) :=
    ⟨hw.of_le hle (fun i ↦ (paired_component hz i).1),F,f,hf,hz⟩
  exact (assignment a xs).unique (interpreted a xs h.1 hu hv) h ▸ hv

theorem subquotients [IsTopologicalAddGroup X] [T2Space Y]
    (h : (assignment a xs).has t v) (hv : onOrbit a xs t v)
    (q : X →L[ℂ] Y) (ho : IsOpenMap q) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    ∃ b c, ((assignment a xs).has (restricted t q.ker (kernel_stable he)) b ∧
      onOrbit a xs (restricted t q.ker (kernel_stable he)) b) ∧
      ((assignment a xs).has r c ∧ onOrbit a xs r c) ∧ v = b+c := by
  obtain ⟨b,c,hb,hc,heq⟩ := (assignment a xs).exact h q ho hq he
  obtain ⟨hw,F,f,hf,hp⟩ := hv
  have hf' : fullClass a xs t ((associated (index S xs) (shared_covers a)).value f.compact) :=
    ⟨h.2.1,F,f,hf,rfl⟩
  obtain ⟨u,z,hu,hz,e⟩ := Layers.Computes.exact hf' q ho hq he
  refine ⟨b,c,⟨hb,recover a hb hu hp hw ?_⟩,⟨hc,recover a hc hz hp hw ?_⟩,heq⟩
  · rw [e]
    exact le_add_of_nonneg_right hz.positive
  · rw [e]
    exact le_add_of_nonneg_left hu.positive

def lines (xs : DualPart) : InductionStep.Associated.{0} S.G where
  has t v := (assignment a xs).has t v ∧ onOrbit a xs t v
  unique h g := (assignment a xs).unique h.1 g.1
  effective h := (assignment a xs).effective h.1
  zero h := (assignment a xs).zero h.1
  exact h := subquotients a h.1 h.2

theorem line_reading (xs : DualPart) : interpretation a xs (lines a xs) :=
  fun hs hu hv ↦ ⟨interpreted a xs hs hu hv,hv⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
