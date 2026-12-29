import CombUnipotent.Theory.JAMSLinearCharacter

/-! # Central character orbits on doubled half-neutral coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Continuation.AV

theorem flagChar_on {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B :
    Basis (Fin n) ℂ V) (l : List ℤ) :
    onGenerator ((roots B (Equiv.refl _)).relations (flagWeight B l)) (flagChar B l) := by
  exact (roots B (Equiv.refl _)).centre_theorem.system.on_verma (flagWeight B l)

theorem flagChar_orbit {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B
    : Basis (Fin n) ℂ V) (l k : List ℤ) :
    flagChar B l = flagChar B k ↔ ∃ w : (roots B (Equiv.refl _)).weyl, w.val (flagWeight B l) =
      flagWeight B k := by
  exact (roots B (Equiv.refl _)).centre_orbits (roots B (Equiv.refl _)).centre_theorem.system (flagWeight B l) (flagWeight B k)

theorem basisChar_eq {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B :
    Basis (Fin n) ℂ V) (l k : List ℤ) :
    basisChar B l = basisChar B k ↔ flagChar B l = flagChar B k := by
  change pullCharacter (linearModel B) (flagChar B l) =
      pullCharacter (linearModel B) (flagChar B k) ↔ flagChar B l = flagChar B k
  exact (pullCharacter_injective (linearModel B)).eq_iff

theorem weyl_orbit_iff_arrange {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] (B : Basis (Fin n) ℂ V) (l k : List ℤ) :
    (∃ w : (roots B (Equiv.refl _)).weyl, w.val (flagWeight B l) = flagWeight B k) ↔ ∃ g :
      Equiv.Perm (Fin n), halfWeight B (Equiv.refl _) (arrange g.symm (listEntry l)) =
      flagWeight B k := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨g, hg⟩ := (weylEquiv B (Equiv.refl _)).surjective w
    rw [← hg] at hw
    refine ⟨g, ?_⟩
    exact (weyl_halfWeight B (Equiv.refl _) g (listEntry (n := n) l)).symm.trans hw
  · rintro ⟨g, hg⟩
    refine ⟨weylEquiv B (Equiv.refl _) g, ?_⟩
    exact (weyl_halfWeight B (Equiv.refl _) g (listEntry (n := n) l)).trans hg

theorem halfWeight_injective {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (B : Basis (Fin n) ℂ V) :
    Function.Injective (halfWeight B (Equiv.refl _)) := by
  intro v w h
  have he : (fun i ↦ (v i : ℂ) / 2) = (fun i ↦ (w i : ℂ) / 2) :=
    (numberedWeight B (Equiv.refl _)).injective h
  funext i
  have hi : (v i : ℂ) / 2 = (w i : ℂ) / 2 := congrFun he i
  have hv : (v i : ℂ) = (w i : ℂ) := by
    simpa only [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using
      congrArg (fun t : ℂ ↦ t * 2) hi
  exact_mod_cast hv

end BMSZ.Theory.Paper.JAMS.Family
