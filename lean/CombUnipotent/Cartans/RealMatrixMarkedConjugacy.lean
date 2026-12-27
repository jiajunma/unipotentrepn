import CombUnipotent.Cartans.RealMatrixMarkedCharacters

/-! # SO-conjugacy of the oriented real Cartan and its entire family of characters -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n} {x y : Marked ω e o} {f : V ≃ₗ[ℂ] V}

def Marked.sameLines (x y : Marked ω e o) (f : V ≃ₗ[ℂ] V) :=
  ∀ i : Fin (2*n), ∃ c : ℂ, c ≠ 0 ∧
    f (flag x.place o x.param.chart i) = c • flag y.place o y.param.chart i

theorem from_lines (h : x.sameLines y f) :
    transports (matrixOf (x.place.through y.place f))
      (Merge t s r A x.param.chart) (Merge t s r A y.param.chart) := by
  intro u
  obtain ⟨c,hc,he⟩ := h (slots o u)
  let i := onLines (Merge t s r A x.param.chart) u
  let j := onLines (Merge t s r A y.param.chart) u
  have hm : x.place.through y.place f (letter i) = c • letter j := by
    have hv := congrArg y.place.P.map he
    rw [← x.place.through_map y.place,flag_map,map_smul,flag_map] at hv
    simpa only [i,j,lines,Equiv.trans_apply,Equiv.symm_apply_apply] using hv
  change matrixOf _ i j ≠ 0
  rw [matrixOf_entry]
  change x.place.through y.place f (letter i) j ≠ 0
  rw [hm,Pi.smul_apply,smul_eq_mul,letter_apply,ite_eq_left rfl,mul_one]
  exact hc

theorem full_test (hf : Sends C f x.group y.group) :
    carries (matrixOf (x.place.through y.place f)) x.param y.param ↔
    x.sameLines y f ∧ x.sameCharacter y f := by
  constructor
  · intro hc
    refine ⟨?_,character_test.mpr hc.2⟩
    obtain ⟨⟨g,z⟩,hm,_⟩ := (normalizer _).mp
      ⟨through_orthogonal x.place y.place hf.real,through_normalizes x.place y.place hf⟩
    rw [hm] at hc
    exact fun i ↦ ⟨_,left_ne_zero_of_mul_eq_one (z.property.1 _),
      transport_vectors g z hm hc i⟩
  · exact fun h ↦ ⟨from_lines h.1,character_test.mp h.2⟩

def Related (x y : Marked ω e o) : Prop :=
  ∃ f, Sends C f x.group y.group ∧ LinearMap.det f.toLinearMap = 1 ∧
    x.sameLines y f ∧ x.sameCharacter y f

theorem related_iff (x y : Marked ω e o) : Related x y ↔ point x.param = point y.param := by
  rw [eq_comm (a := point x.param),matrix_conjugacy]
  constructor
  · rintro ⟨f,hf,_,hc⟩
    exact ⟨_,through_orthogonal x.place y.place hf.real,through_normalizes x.place y.place hf,
      (full_test hf).mpr hc⟩
  · rintro ⟨M,ho,hn,hc⟩
    obtain ⟨f,hf,rfl⟩ := realize_matrix x.place y.place ho hn
    exact ⟨f,hf,volume_det hf hc,(full_test hf).mp hc⟩

end BMSZ.Counting.RealMatrix.TypeDModel
