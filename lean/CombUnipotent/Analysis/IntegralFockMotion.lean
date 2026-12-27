import CombUnipotent.Analysis.IntegralFockIndependent

/-! # The normalized left and right Howe motions -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg RootDensity CompactFrame

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank} {l : ℕ}

theorem Adapted.unitary_of_compact (F : Adapted C l) (hd : C.d = -1)
    (g : C.realGroup) (hg : g.val ∈ C.compactGroup) (U : Implementer l)
    (hu : ∀ x z, U.sym (point x z) = point (F.act g x) z) : U.UnitaryFrame := by
  apply (F.canonical g hd).unitary
  · intro x y
    obtain ⟨x,rfl⟩ := (read l).surjective x
    obtain ⟨y,rfl⟩ := (read l).surjective y
    rw [F.canonical_read,F.canonical_read,read_metric,read_metric,F.inner_preserved g hg]
  · intro p
    obtain ⟨x,z,rfl⟩ := point_surj p
    rw [hu,F.canonical_point]

structure DualMotion (X : Defining s t) (Y : Defining a r) (l : ℕ) where
  howe : X.space.IsHoweDual Y.space
  basis : Adapted (X.space.howeSpace Y.space howe) l
  first : Canonical.Action G l
  last : Canonical.Action H l
  src : ∀ g x z, (first.lift g).sym (point x z) =
    point (basis.act (pair howe (X.data.rep g) 1) x) z
  tgt : ∀ h x z, (last.lift h).sym (point x z) =
    point (basis.act (pair howe 1 (Y.data.rep h)) x) z

namespace DualMotion
variable {X : Defining s t} {Y : Defining a r} (D : DualMotion X Y l)

theorem first_unitary (g : G) (hg : g ∈ Kernel.compact X.data.rep) :
    (D.first.lift g).UnitaryFrame :=
  D.basis.unitary_of_compact rfl (pair D.howe (X.data.rep g) 1)
    (X.space.howeAction_mem_compactGroup Y.space D.howe (a := (X.data.rep g).val)
      (b := (1 : Y.space.realGroup).val) hg Y.space.compactGroup.one_mem)
    (D.first.lift g) (D.src g)

theorem last_unitary (b : H) (hb : b ∈ Kernel.compact Y.data.rep) :
    (D.last.lift b).UnitaryFrame :=
  D.basis.unitary_of_compact rfl (pair D.howe 1 (Y.data.rep b))
    (X.space.howeAction_mem_compactGroup Y.space D.howe (a := (1 : X.space.realGroup).val)
      (b := (Y.data.rep b).val) X.space.compactGroup.one_mem hb)
    (D.last.lift b) (D.tgt b)

theorem commute (g : G) (b : H) (p : Point l) :
    (D.last.lift b).sym ((D.first.lift g).sym p) =
    (D.first.lift g).sym ((D.last.lift b).sym p) := by
  obtain ⟨x,z,rfl⟩ := point_surj p
  rw [D.src,D.tgt,D.tgt,D.src,← D.basis.act_mul,← D.basis.act_mul,← pair_mul,← pair_mul,
    one_mul,mul_one,mul_one,one_mul]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]
  [LocallyCompactSpace H] (hs : Function.Surjective X.data.rep)
  (u : D.first.Split) (v : D.last.Split)

def oscillator (hs : Function.Surjective X.data.rep) :
    Oscillator (G × H) l :=
  u.oscillator.product v.oscillator (u.commute v (Kernel.determines_of_surjective _ hs)
    D.first_unitary D.commute)

theorem implements : Implements D.basis X.data.rep Y.data.rep (D.oscillator u v hs) := by
  rintro ⟨g,b⟩ x z
  change (D.first.lift g).sym ((D.last.lift b).sym (point x z)) = _
  rw [D.tgt,D.src,← D.basis.act_mul,← pair_mul,mul_one,one_mul]

def dualPair : DualPair X Y (D.oscillator u v hs) :=
  ⟨D.howe,D.basis,D.implements hs u v⟩

theorem compact (g : G) (b : H) (hg : g ∈ Kernel.compact X.data.rep)
    (hb : b ∈ Kernel.compact Y.data.rep) :
    (D.oscillator u v hs).vacuum (g,b) = (u.z g : ℂ) * (v.z b : ℂ) := by
  rw [Oscillator.vacuum_eq]
  change pairing ((u.oscillator.atPoint g).op ((v.oscillator.atPoint b).op
    (Vacuum.vector l))) _ = _
  rw [v.vacuum (D.last_unitary b hb),map_smul,u.vacuum (D.first_unitary g hg),
    smul_smul,pairing_wave,map_smul,inner_smul_right,← pairing_wave,unit,mul_one,mul_comm]

end DualMotion
end BMSZ.Analysis.Symplectic
