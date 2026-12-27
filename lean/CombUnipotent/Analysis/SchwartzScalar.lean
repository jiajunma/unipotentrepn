import CombUnipotent.Analysis.SchwartzRestriction

/-! # Determination of the restriction from just the compact vacuum coefficients -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

variable {l m n : ℕ} {Γ G H L : Type*} [Group Γ] [Group G] [Group H] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L]
  (A : Orth l m n) (O : Oscillator L n) (B : Oscillator G l) (C : Oscillator H m)
  (f : Γ →* L) (u : Γ →* G) (v : Γ →* H)

variable {A O B C f u v} {g h : Γ} {a b : ℂ}

theorem Same.vacuum (ha : Same A O B C f u v g a) :
    O.vacuum (f g) = a * (B.vacuum (u g) * C.vacuum (v g)) := by
  rw [Oscillator.vacuum_eq,Oscillator.vacuum_eq,Oscillator.vacuum_eq,
    ← identify_vacuum A,ha,← identify_pair A]
  rw [pairing_wave,pairing_wave,map_smul,inner_smul_right]

variable (A O B C f u v)

theorem restriction_scalar (K : Subgroup Γ) (hk : Determines K)
    (hm : ∀ g, Motion A (O.atPoint (f g)) (B.atPoint (u g)) (C.atPoint (v g)))
    (hn : ∀ g, O.vacuum (f g) ≠ 0)
    (hv : ∀ k ∈ K, O.vacuum (f k) = B.vacuum (u k) * C.vacuum (v k))
    (g : Γ) (x : Model l) (y : Model m) :
    (O.atPoint (f g)).op (identify A (pureTensor x y)) =
      identify A (pureTensor ((B.atPoint (u g)).op x) ((C.atPoint (v g)).op y)) := by
  obtain ⟨χ,hχ⟩ := scalar_character A O B C f u v hm
  have he : ∀ k ∈ K, χ k = 1 := by
    intro k h
    apply mul_right_cancel₀ (hn k)
    have he := (hχ k).vacuum
    rw [← hv k h] at he
    exact he.symm.trans (one_mul _).symm
  rw [hχ,hk χ he g,one_smul]

section
variable {Y : Type*} [Group Y] [TopologicalSpace Y]
  {P : Oscillator (L × H) n} {Q : Oscillator (H × G) l} {R : Oscillator (Y × H) m}
  {j : G →* L} {ι : Y →* L}

omit [TopologicalSpace L] [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] in
def embed (hc : ∀ g y, Commute (j g) (ι y)) : G × Y × H →* L × H where
  toFun g := (j g.1 * ι g.2.1,g.2.2)
  map_one' := by simp
  map_mul' g k := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    exact Prod.ext (by simp only [Prod.fst_mul,mul_assoc]; rw [← mul_assoc (j k.1), (hc k.1 g.2.1).eq, mul_assoc]) rfl

theorem tensor_restriction {K : Subgroup G} {D : Subgroup Y} {E : Subgroup H}
    (hg : Determines K) (hy : Determines D) (hh : Determines E)
    (hc : ∀ g y, Commute (j g) (ι y))
    (hm : ∀ g y h, Motion A (P.atPoint (j g * ι y,h))
      (Q.atPoint (h,g)) (R.atPoint (y,h))) (hn : ∀ z, P.vacuum z ≠ 0)
    (hv : ∀ g ∈ K, ∀ y ∈ D, ∀ h ∈ E,
      P.vacuum (j g * ι y,h) = Q.vacuum (h,g) * R.vacuum (y,h)) :
    TensorIdentification.Splits (identify A) P Q R j ι := by
  let u : G × Y × H →* H × G :=
    ((MonoidHom.snd Y H).comp (MonoidHom.snd G (Y × H))).prod (MonoidHom.fst G (Y × H))
  refine ⟨identify_norm A,fun g y h x z ↦ ?_⟩
  exact restriction_scalar A P Q R (embed hc) u (MonoidHom.snd G (Y × H)) _
    (hg.prod (hy.prod hh)) (fun _ ↦ hm _ _ _) (fun _ ↦ hn _)
    (fun a t ↦ hv a.1 t.1 a.2.1 t.2.1 a.2.2 t.2.2) (g,y,h) x z

end

end BMSZ.Analysis.Heisenberg.Kernel
