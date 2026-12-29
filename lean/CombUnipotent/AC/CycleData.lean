import CombUnipotent.AC.Reduced

/-! # The full reading and extension across powers of the orbit ideal -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

def read (s : Cover G Q) (xs : DualPart) (v : G → M →+ M) : KGroup s xs :=
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  if d : Compatible s v then reducedClass d xs else 0

theorem read_eq [m : Module ℂ M] [IsScalarTower ℂ (Poly V) M]
    (d : Compatible s v) (xs : DualPart) : read s xs v = reducedClass d xs := by
  have h : Module.compHom M (algebraMap ℂ (Poly V)) = m :=
    Module.ext' _ _ (fun c x ↦ IsScalarTower.algebraMap_smul (Poly V) c x)
  subst m
  unfold read
  dsimp only
  rw [dite_eq_left d]

theorem read_zero [Subsingleton M] (s : Cover G Q) (xs : DualPart) (v : G → M →+ M) :
    read s xs v = 0 := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨_,_,d,_⟩ := domain_iff.mp (domain_zero s xs v)
  rw [read_eq d]
  exact reduced_zero d (fun _ ↦ inferInstance)

theorem read_pos (h : Domain s xs v) : 0 ≤ read s xs v := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨hm,_,d,hr⟩ := domain_iff.mp h
  rw [read_eq d]
  exact reduced_pos hr xs

theorem read_add (e : Seq (S := Poly V) u v w) (h : Domain s xs v)
    (hi : output Q xs ≤ Module.annihilator (Poly V) M) :
    read s xs v = read s xs u + read s xs w := by
  let _ := Module.compHom L (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) L
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  let _ := Module.compHom N (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) N
  obtain ⟨hm,_,d,hr⟩ := domain_iff.mp h
  rw [read_eq d,read_eq (compatible_left d e),read_eq (compatible_right d e)]
  exact reduced_add e (rational_left d e hr) hr (rational_right d e hr) hi

def data (s : Cover G Q) (xs : DualPart) : Data.{0} (Poly V) G (KGroup s xs) (output Q xs) where
  good := Domain s xs
  zero := domain_zero s xs
  depth h := h.2.1
  stable := domain_stable
  short := domain_short
  read := read s xs
  empty := read_zero s xs
  pos h _ := read_pos h
  add := read_add

/-- The assignment of JAMS §8.1 applied to the whole complex compact
group, including representations with mixed central character. -/
def classes (s : Cover G Q) (xs : DualPart) : Associated.{0} (Poly V) G (KGroup s xs) :=
  (data s xs).associated

theorem domain (s : Cover G Q) (xs : DualPart) (v : G → M →+ M) :
    (classes s xs).valid v ↔ Domain s xs v := Iff.rfl

theorem thin [Module ℂ M] [IsScalarTower ℂ (Poly V) M] (d : Compatible s v)
    (h : (classes s xs).valid v) (hi : output Q xs ≤ Module.annihilator (Poly V) M) :
    (classes s xs).value v = reducedClass d xs :=
  ((data s xs).thin h hi).trans (read_eq d xs)

end BMSZ.AC.Mixed
