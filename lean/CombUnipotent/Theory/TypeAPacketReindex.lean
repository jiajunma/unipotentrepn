import CombUnipotent.Theory.TypeAPacketUnitary

/-! # Putting the actual classes in the wall model -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Counting Counting.JInduction Counting.Continuation Counting.Symmetric
open scoped Classical

namespace Wall
variable {H V B U T W : Type} [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ H V}
  (e : Evaluation ρ B U W) (f : U ≃ T)

/-- Express the given evaluation in the coordinate basis of another index set. -/
def coordinates [Fintype T] : Evaluation ρ B T (T → ℂ) where
  ev := LinearMap.pi fun t ↦ (e.irr.coord (f.symm t)).comp e.ev
  basal := e.basal
  irr := Pi.basisFun ℂ T
  lift := e.lift ∘ f.symm
  hit t := by
    funext s
    change e.irr.repr (e.ev (e.basal (e.lift (f.symm t)))) (f.symm s) = _
    rw [e.hit]
    simp [Finsupp.single_apply,Pi.single_apply]
  survives b h := by
    have he : e.ev (e.basal b) ≠ 0 := by
      intro hz
      apply h
      funext s
      change e.irr.repr (e.ev (e.basal b)) (f.symm s) = 0
      rw [hz,map_zero]
      rfl
    obtain ⟨u,hu⟩ := e.survives b he
    exact ⟨f u,by simp [hu]⟩
  wall b h := by
    apply e.wall
    apply e.irr.repr.injective
    ext u
    have he := congrFun h (f u)
    change e.irr.repr (e.ev (e.basal b)) (f.symm (f u)) = 0 at he
    rw [f.symm_apply_apply] at he
    simpa using he
  fixed g := by
    ext v t
    change e.irr.repr (e.ev (ρ g v)) (f.symm t) = e.irr.repr (e.ev v) (f.symm t)
    rw [show e.ev (ρ g v) = e.ev v from LinearMap.congr_fun (e.fixed g) v]

end Wall

namespace WallReading
variable {xs : DualPart} {hs : xs.SortedGE} {p : ℕ} {M : A.Model hs p}
  {T U : Type} (r : WallReading M T) (e : T ≃ U)

abbrev finite : Fintype U :=
  Fintype.ofInjective (r.eval.lift ∘ e.symm) (r.eval.lift_injective.comp e.symm.injective)

/-- Use the point evaluation itself to label the irreducibles.
Only the coherent modules, filtration, and family data of M are retained. -/
def native : A.Model hs p where
  ρ := M.ρ
  cut := M.cut
  U := U
  irreds := r.finite e
  C := M.C
  cell := M.cell
  label := M.label
  I := M.I
  basis := M.basis
  ev := let := r.finite e
        (Wall.coordinates r.eval e).ev
  lift := r.eval.lift ∘ e.symm

theorem translation : (r.native e).Translation := by
  let := r.finite e
  exact ⟨Wall.coordinates r.eval e,rfl,rfl,r.common,rfl⟩

theorem witness (hf : M.Filtration) (hd : M.FamiliesA) :
    Nonempty (r.native e).Witness :=
  (r.native e).combine (r.translation e) hf hd

theorem native_lift (w : M.Witness) (u : U) :
    (r.native e).lift u = M.lift ((r.classes w).symm (e.symm u)) := by
  rw [← r.lifts w,Equiv.apply_symm_apply]
  rfl

theorem native_ev (w : M.Witness) (v : M.cut.V) (u : U) :
    (r.native e).ev v u = M.ev v ((r.classes w).symm (e.symm u)) := by
  rw [← r.coordinate w,Equiv.apply_symm_apply]
  rfl

end WallReading

end BMSZ.Theory.TypeAPacket
