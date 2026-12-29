import CombUnipotent.Analysis.IntegralBundlePath

/-!
# Summing the ranks of two successive quotient fibres

A choice of incident maps is needed only on a legal branch. The ranks of
the two coinvariant spaces are computed, not supplied as hypotheses. We
also allow a different fibre module at each orbit in a finite sum.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module LinearMap BMSZ.Orbit
open BMSZ.Analysis BMSZ.Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Polarized Characters
open SYD (hd cols base remove eqPair sig signatures Situation)
open scoped Classical

variable {W G : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [Group G] {D : ClassicalSpace W} {s : Cover G D}
  {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}
  {y : Module.End ℂ W} {E F J : SYD} {xs : DualPart} {k : Kind}

/-- Kernel descent at the source, independent of any intermediate signature. -/
def Genuine (_d : Polarized.Compatible s u) : Prop :=
  ∀ i, s.rep i = 1 → ∀ m : M, s.vacuum i • u i m = m

def Cut (E : SYD) (e : Signs) : Prop := e.1 + e.2 = 1 ∧ e ≤ hd E

def finish (E : SYD) (q : Signs) := (q - base E) :: E

def drop (E : SYD) (e : Signs) := (0,0) :: remove E e

def target (k : Kind) (xs : DualPart) (E : SYD) :=
  sig E + eqPair (kappa k xs.sum (cols E).sum)

/-- Supply witnesses only on branches where a rank can depend on a
one-dimensional complement. On a naive branch the two-step rank is
computed independently by 'NaivePath.both_naive'. -/
structure Choices (s : Cover G D) (k : Kind) (xs : DualPart) (y : Module.End ℂ W) (E : SYD) where
  size : finrank ℂ W = (cols E).sum
  bd : k = .B ∨ k = .D → ∀ p ∈ signatures k xs.sum, base E ≤ p →
    ∀ e, Cut (finish E p) e →
      {r : Path s xs y E (finish E p) (drop (finish E p) e) // ∀ i, r.t.vacuum i = 1}
  cm : k = .C ∨ k = .M → (cols E).sum ≠ xs.tail.sum →
    ∀ e, Cut E e → NaivePath s xs y E (drop E e) (finish (drop E e) (target k xs E))

namespace Choices

variable (a : Choices s k xs y E)

def secondCut (d : Polarized.Compatible s u) (p e : Signs) : ℕ :=
  if h : (k = .B ∨ k = .D) ∧ p ∈ signatures k xs.sum ∧ base E ≤ p ∧ Cut (finish E p) e then
    let r := a.bd h.1 p h.2.1 h.2.2.1 e h.2.2.2
    r.val.orthogonalRank d r.property
  else 0

def firstCut (d : Polarized.Compatible s u) (e : Signs) : ℕ :=
  if h : (k = .C ∨ k = .M) ∧ (cols E).sum ≠ xs.tail.sum ∧ Cut E e then
    (a.cm h.1 h.2.1 e h.2.2).rank d
  else 0

def ranks (d : Polarized.Compatible s u) : SYD.Bundle.Ranks where
  source := finrank ℂ (Fibre M y)
  firstCut := a.firstCut d
  twisted := a.firstCut (Cycle.multiplied d (character s 1 1))
  secondCut := a.secondCut d

theorem bdData (h : Situation k xs E) (ho : k = .B ∨ k = .D) (hg : Genuine d) :
    SYD.Bundle.BDData k xs E (finrank ℂ (Fibre M y)) (a.secondCut d) := by
  intro p hp hb e he hl
  have hc : Cut (finish E p) e := ⟨he, hl⟩
  have hf : BMSZ.Orbit.orthogonal k := by rcases ho with rfl|rfl <;> rfl
  have hn := a.size.trans (h.good.naive (Or.inl hf))
  rw [secondCut, dite_eq_left ⟨ho,hp,hb,hc⟩]
  exact Path.orthogonalRank_eq _ hn (descended_of_scalar d _ _ hg) _

variable [Module.Finite (Poly W) M]

theorem cmData (h : Situation k xs E) (ho : k = .C ∨ k = .M) (hg : Genuine d) :
    SYD.Bundle.CMData xs E (finrank ℂ (Fibre M y))
      (a.firstCut d) (a.firstCut (Cycle.multiplied d (character s 1 1))) := by
  intro hn e he hl
  have hc : Cut E e := ⟨he, hl⟩
  rw [Pi.add_apply, firstCut, firstCut, dite_eq_left ⟨ho,hn,hc⟩, dite_eq_left ⟨ho,hn,hc⟩]
  have hw : Good k xs (finrank ℂ W) := a.size.symm ▸ h.good
  exact (a.cm ho hn e hc).determinant_pair hw (a.size.symm ▸ hn) (descended_of_scalar d _ _ hg)

theorem valid (h : Situation k xs E) (hg : Genuine d) :
    (a.ranks d).Valid k xs E := by
  cases k with
  | B => exact a.bdData h (Or.inl rfl) hg
  | D => exact a.bdData h (Or.inr rfl) hg
  | C => exact a.cmData h (Or.inl rfl) hg
  | M => exact a.cmData h (Or.inr rfl) hg
  | Cstar | Dstar => trivial

theorem formula (h : Situation k xs E) (hn : quaternionic k → xs.sum % 2 = 0)
    (hg : Genuine d) :
    (a.ranks d).lift k xs E (kappa k xs.sum (cols E).sum) =
      (finrank ℂ (Fibre M y) : ℤ) • SYD.doubleFactor k •
        SYD.induced k.dual (kappa k xs.sum (cols E).sum) E :=
  SYD.Bundle.term h hn (a.valid h hg)


/-- Independence of representatives after summing both signs or twists.
An individual rank at a cut is allowed to vary. -/
theorem independent (b : Choices s k xs y E) (h : Situation k xs E)
    (hn : quaternionic k → xs.sum % 2 = 0) (hg : Genuine d) :
    (a.ranks d).lift k xs E (kappa k xs.sum (cols E).sum) =
      (b.ranks d).lift k xs E (kappa k xs.sum (cols E).sum) := by
  rw [a.formula h hn hg,b.formula h hn hg]

/-- The same assertion for different graded modules and different source
points, allowing several occurrences of a signed diagram and virtual sums. -/
theorem sum {ι : Type*} (A : Finset ι) (c : ι → ℤ)
    (points : ι → Module.End ℂ W) (rows : ι → SYD)
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (Poly W) (N i)]
    [∀ i, Module ℂ (N i)] [∀ i, IsScalarTower ℂ (Poly W) (N i)]
    [∀ i, Module.Finite (Poly W) (N i)]
    {v : ∀ i, G → N i →+ N i} (action : ∀ i, Polarized.Compatible s (v i))
    (a : ∀ i, Choices s k xs (points i) (rows i))
    (hn : quaternionic k → xs.sum % 2 = 0)
    (h : ∀ i ∈ A, Situation k xs (rows i) ∧ Genuine (action i)) :
    let l := kappa k xs.sum (finrank ℂ W)
    ∑ i ∈ A, c i • ((a i).ranks (action i)).lift k xs (rows i) l =
      SYD.doubleFactor k • SYD.inductionMap k.dual l
        (∑ i ∈ A, c i • (finrank ℂ (Fibre (N i) (points i)) : ℤ) • SYD.basis (rows i)) := by
  apply SYD.Bundle.prop_10_5 A c rows (fun i ↦ (a i).ranks (action i)) hn
  intro i hi
  obtain ⟨hh,hg⟩ := h i hi
  exact ⟨hh,(a i).size.symm,(a i).valid hh hg⟩

end Choices

/-- For zero defect the two actual quotient ranks are individually
the source rank, even after the determinant twist. -/
theorem NaivePath.naive_twists (p : NaivePath s xs y E F J) (hg : Genuine d)
    (hn : finrank ℂ W = xs.tail.sum) :
    p.rank d = finrank ℂ (Fibre M y) ∧
    p.rank (Cycle.multiplied d (character s 1 1)) = finrank ℂ (Fibre M y) := by
  have hi := descended_of_scalar d p.t p.f hg
  refine ⟨p.both_naive hn hi,p.both_naive hn (descended_twist hi ?_)⟩
  intro i he
  rw [character_det,he]
  exact LinearMap.det_id

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
