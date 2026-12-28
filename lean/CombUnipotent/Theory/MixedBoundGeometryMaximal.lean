import CombUnipotent.Theory.MixedBoundGeometryEstimates

/-! # Comparing a genuine representation with either maximal lift -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


variable {D : LocalData} [LocalAssumptions D] (P : Central.Parameters D S)
  (X : Smooth S) (F : Layers S.V X.E)

theorem quotient_growth (ht : Nontrivial X.E)
    (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
    {n : ℕ} (hg : Growth (Annihilator.ideal X.d) n) : Growth P.left n := by
  obtain ⟨M,hm,hm'⟩ := Central.extend (Annihilator.proper X.d)
  have h := (GoodParameter.equations P).mpr hz
  have hc := (P.F.all_maximal P.duflo P.χ M).mp ⟨hm',fun z ↦ hm (h z)⟩
  have hq := hg.quotient hm
  rcases hc with rfl|rfl
  · exact hq
  exact companion P.duflo P.F P.χ hq

/-- The point supplied by the dimension estimate has precisely the
required columns. This uses no Noetherianity or simplicity. -/
theorem open_point (ho : DualOrbit S.rows (root S.sig.kind)) (ht : Nontrivial X.E)
    (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
    (hl : Lower u P) {x : End ℂ S.V} (hx : x ∈ S.space.g) (hb : Below x u.orbit)
    {n : ℕ} (hg : Growth (Annihilator.ideal X.d) n)
    (hd : ∀ ys, HasColumns x ys → 2 * (n:ℤ) ≤ dimension S ys) :
    HasColumns x u.orbit ∧ dimension S u.orbit = 2 * (n:ℤ) ∧
    ∀ d < n, ¬ Growth P.left d := by
  obtain ⟨ys,hy⟩ := bounded_columns u hb
  have h₁ := hl n (quotient_growth P X ht hz hg)
  have h₂ := hd ys hy
  have h₃ := compare u ho hy hb
  refine ⟨exact_shape u ho hx hy hb (h₁.trans h₂),h₁.antisymm (h₂.trans h₃),?_⟩
  intro d hd' h
  have := hl d h
  omega

end BMSZ.Theory.MixedBound
