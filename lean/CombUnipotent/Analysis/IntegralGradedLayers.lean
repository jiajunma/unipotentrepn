import CombUnipotent.Analysis.IntegralGradedSymbol

/-! # The associated graded space and its polynomial action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Indexing starts at the zero subspace. The first nonzero layer may
be in degree one. An operator raises degree by at most one and its
commutator with another operator has the same bound. -/
structure Layers (V X : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] where
  space : ℕ → Submodule ℂ X
  start : space 0 = ⊥
  mono : Monotone space
  act : Coordinate V → Module.End ℂ X
  step : ∀ a n x, x ∈ space n → act a x ∈ space (n+1)
  bracket : ∀ a b n x, x ∈ space n →
    act a (act b x) - act b (act a x) ∈ space (n+1)

namespace Layers
variable (F : Layers V X)

/-- Finite sequences, with their degree bounds. -/
def sections : Submodule ℂ (ℕ → X) where
  carrier := {z | (∀ n, z n ∈ F.space n) ∧ ∃ N, ∀ n ≥ N, z n = 0}
  zero_mem' := ⟨fun n ↦ (F.space n).zero_mem,0,fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨ha,n,hn⟩ ⟨hb,m,hm⟩
    refine ⟨fun i ↦ (F.space i).add_mem (ha i) (hb i),max n m,fun i hi ↦ ?_⟩
    rw [Pi.add_apply,hn i (le_of_max_le_left hi),hm i (le_of_max_le_right hi),add_zero]
  smul_mem' := by
    rintro c a ⟨ha,n,hn⟩
    exact ⟨fun i ↦ (F.space i).smul_mem c (ha i),n,fun i hi ↦ by
      rw [Pi.smul_apply,hn i hi,smul_zero]⟩

def lower : Submodule ℂ F.sections where
  carrier := {z | ∀ n, z.val (n+1) ∈ F.space n}
  zero_mem' n := (F.space n).zero_mem
  add_mem' ha hb n := (F.space n).add_mem (ha n) (hb n)
  smul_mem' c _ ha n := (F.space n).smul_mem c (ha n)

abbrev Gr := F.sections ⧸ F.lower

def move (a : Coordinate V) (z : F.sections) : ℕ → X
  | 0 => 0
  | n+1 => F.act a (z.val n)

def shift (a : Coordinate V) : Module.End ℂ F.sections where
  toFun z := ⟨F.move a z, by
    obtain ⟨N,hN⟩ := z.prop.2
    refine ⟨?_,N+1,?_⟩
    · rintro (_|n)
      · exact (F.space 0).zero_mem
      exact F.step a n _ (z.prop.1 n)
    rintro (_|n) hn
    · omega
    rw [move,hN n (by omega),map_zero]⟩
  map_add' z w := by
    apply Subtype.ext
    funext n
    cases n <;> simp [move]
  map_smul' c z := by
    apply Subtype.ext
    funext n
    cases n <;> simp [move]

@[simp] theorem degree_zero (z : F.sections) : z.val 0 = 0 := by
  have h := z.prop.1 0
  rwa [F.start,Submodule.mem_bot] at h

theorem stable (a : Coordinate V) : F.lower ≤ F.lower.comap (F.shift a) := by
  intro z hz
  rintro (_|n)
  · change F.act a (z.val 0) ∈ F.space 0
    rw [degree_zero,map_zero]
    exact (F.space 0).zero_mem
  exact F.step a n _ (hz n)

def symbol (a : Coordinate V) : Module.End ℂ F.Gr :=
  F.lower.mapQ F.lower (F.shift a) (F.stable a)

@[simp] theorem symbol_mk (a : Coordinate V) (z : F.sections) :
    F.symbol a (F.lower.mkQ z) = F.lower.mkQ (F.shift a z) := rfl

theorem commute (a b : Coordinate V) : Commute (F.symbol a) (F.symbol b) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  change F.symbol a (F.symbol b (F.lower.mkQ z)) = F.symbol b (F.symbol a (F.lower.mkQ z))
  rw [symbol_mk,symbol_mk,symbol_mk,symbol_mk,← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rintro (_|n)
  · change F.act a 0 - F.act b 0 ∈ F.space 0
    rw [map_zero,map_zero,sub_zero]
    exact (F.space 0).zero_mem
  exact F.bracket a b n _ (z.prop.1 n)

instance polynomial : Module (Poly V) F.Gr :=
  Module.compHom F.Gr (Symbol.algebra F.symbol F.commute).toRingHom

theorem smul_eq (P : Poly V) (z : F.Gr) :
    P • z = Symbol.algebra F.symbol F.commute P z := rfl

@[simp] theorem X_smul (a : Coordinate V) (z : F.Gr) :
    MvPolynomial.X (R := ℂ) a • z = F.symbol a z := by rw [smul_eq,Symbol.linear]

end Layers

end BMSZ.Analysis.SectionTen.Moment
