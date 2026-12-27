import CombUnipotent.Analysis.SymplecticFactor

/-! # From the action on Hom to the Schrödinger chart -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {hd : C.IsHoweDual D}
  {n m c z z' : ℕ} {t : Coord n} {r : Coord m}
open ClassicalSpace Heisenberg
variable {K : Type*} [TopologicalSpace K]
  (R : Rotations K l) (F : Adapted (C.howeSpace D hd) l)

omit [FiniteDimensional ℂ W] in
include R F in
theorem normal {g : C.realGroup} {h : D.realGroup}
    (P : Factor g c z t) (Q : Factor h c z' r) (T : Implementer l)
    (ht : ∀ x s, T.sym (point x s) = point (F.act (pair hd g h) x) s) :
    Nonempty (Implementer.Frame R.rot T c z z' t r) := by
  obtain ⟨w,U,⟨hw⟩,hu,hA⟩ := spectrum F P.p Q.p P.diag.b Q.diag.b P.spec Q.spec
    P.diag.eigen Q.diag.eigen P.reverse Q.reverse
  have hK : (pair hd P.k Q.k).val ∈ (C.howeSpace D hd).compactGroup :=
    C.howeAction_mem_compactGroup D hd P.compact Q.compact
  let L := F.rotation _ hK
  have hs (x s) : T.sym (point x s) = point (L (F.act (pair hd P.p Q.p) x)) s := by
    rw [ht,congrArg₂ (pair hd) P.eq Q.eq,pair_mul,F.act_mul]
    rfl
  obtain ⟨j,k,hjk⟩ := R.split U L _ hu (F.commutes _ hK) hs hA
  refine ⟨_,_,w,P.spec.dual,Q.spec.dual,?_,k,j,hjk⟩
  simpa only [inv_inv] using hw

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (g : G → C.realGroup) (h : H → D.realGroup) (A : Oscillator (G × H) l)

/-- The covariance required of the oscillator representation on a dual pair,
including covers through their projection to the two linear groups. -/
def Implements : Prop :=
  ∀ a : G × H, ∀ x s, (A.atPoint a).sym (point x s) =
    point (F.act (pair hd (g a.1) (h a.2)) x) s

def frames (e : Implements F g h A) (t : G → Analysis.Coord n) (r : H → Analysis.Coord m)
    (ht : ∀ x, Nonempty (Factor (g x) c z (t x))) (hr : ∀ y, Nonempty (Factor (h y) c z' (r y))) :
    Oscillator.CartanFrames K A c z z' (t ∘ Prod.fst) (r ∘ Prod.snd) where
  rot := R.rot
  continuous := R.continuous
  unitary := R.unitary
  frames a := normal R F (ht a.1).some (hr a.2).some _ (e a)

include R in
theorem has_frames (e : Implements F g h A) (S S' : RootDensity.Signature)
    (hS : S.Fits C) (hS' : S'.Fits D) (hc : S.copies = S'.copies) :
    ∃ (t : G → Analysis.Coord S.rank) (r : H → Analysis.Coord S'.rank),
      (∀ x, t x ∈ S.chamber) ∧ (∀ y, r y ∈ S'.chamber) ∧
      Nonempty (Oscillator.CartanFrames K A S.copies S.zeroWeights S'.zeroWeights
        (t ∘ Prod.fst) (r ∘ Prod.snd)) := by
  obtain ⟨t,ht⟩ := coords S hS g
  obtain ⟨r,hr⟩ := coords S' hS' h
  exact ⟨t,r,fun x ↦ (ht x).1,fun y ↦ (hr y).1,⟨frames R F g h A e t r
    (fun x ↦ (ht x).2) (fun y ↦ by rw [hc]; exact (hr y).2)⟩⟩

end BMSZ.Analysis.Symplectic
