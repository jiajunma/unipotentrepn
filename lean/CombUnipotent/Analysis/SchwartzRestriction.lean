import CombUnipotent.Analysis.SchwartzCharacters

/-! # The scalar discrepancy is a character on the acting group -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

variable {l m n : ℕ} {Γ G H L : Type*} [Group Γ] [Group G] [Group H] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L]
  (A : Orth l m n) (O : Oscillator L n) (B : Oscillator G l) (C : Oscillator H m)
  (f : Γ →* L) (u : Γ →* G) (v : Γ →* H)

def Same (g : Γ) (c : ℂ) : Prop :=
  ∀ x y, (O.atPoint (f g)).op (identify A (pureTensor x y)) =
    c • identify A (pureTensor ((B.atPoint (u g)).op x) ((C.atPoint (v g)).op y))

variable {A O B C f u v} {g h : Γ} {a b : ℂ}

theorem Same.unique (ha : Same A O B C f u v g a) (hb : Same A O B C f u v g b) :
    a = b := by
  let x := (B.atPoint (u g)).op.symm (Vacuum.vector l)
  let y := (C.atPoint (v g)).op.symm (Vacuum.vector m)
  have he := (ha x y).symm.trans (hb x y)
  simp only [x,y,ContinuousLinearEquiv.apply_symm_apply,identify_vacuum] at he
  exact smul_left_injective ℂ (vector_nonzero n) he

theorem Same.mul (ha : Same A O B C f u v g a) (hb : Same A O B C f u v h b) :
    Same A O B C f u v (g*h) (a*b) := by
  intro x y
  rw [map_mul,map_mul,map_mul,O.mul,B.mul,C.mul,hb,map_smul,ha,smul_smul,mul_comm b]

variable (A O B C f u v)

theorem same_one : Same A O B C f u v 1 1 := by
  intro x y
  rw [map_one,map_one,map_one,O.one,B.one,C.one,one_smul]

theorem scalar_character (hm : ∀ g, Motion A (O.atPoint (f g))
    (B.atPoint (u g)) (C.atPoint (v g))) :
    ∃ χ : Γ →* ℂ, ∀ g, Same A O B C f u v g (χ g) := by
  choose c _ hc using fun g ↦ (hm g).scalar A _ _ _
  have ht : ∀ g, Same A O B C f u v g (c g) := hc
  exact ⟨⟨⟨c,(ht 1).unique (same_one _ _ _ _ _ _ _)⟩,
    fun g h ↦ (ht (g*h)).unique ((ht g).mul (ht h))⟩,ht⟩

theorem restriction (K : Subgroup Γ) (hk : Determines K)
    (hm : ∀ g, Motion A (O.atPoint (f g)) (B.atPoint (u g)) (C.atPoint (v g)))
    (hv : ∀ k ∈ K, (O.atPoint (f k)).op (Vacuum.vector n) =
      identify A (pureTensor ((B.atPoint (u k)).op (Vacuum.vector l))
        ((C.atPoint (v k)).op (Vacuum.vector m)))) (g : Γ) (x : Model l) (y : Model m) :
    (O.atPoint (f g)).op (identify A (pureTensor x y)) =
      identify A (pureTensor ((B.atPoint (u g)).op x) ((C.atPoint (v g)).op y)) := by
  obtain ⟨χ,hχ⟩ := scalar_character A O B C f u v hm
  have he : ∀ k ∈ K, χ k = 1 := by
    intro k h
    have hh := hχ k (Vacuum.vector l) (Vacuum.vector m)
    rw [identify_vacuum,← hv k h] at hh
    have hn := (map_ne_zero_iff _ (O.atPoint (f k)).op.injective).mpr (vector_nonzero n)
    exact smul_left_injective ℂ hn (hh.symm.trans (one_smul _ _).symm)
  rw [hχ,hk χ he g,one_smul]

end BMSZ.Analysis.Heisenberg.Kernel
