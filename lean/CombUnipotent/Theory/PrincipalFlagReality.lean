import CombUnipotent.Theory.PrincipalFlagLevel

/-! # Reality of the actual complete isotropic flag stabilizer -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}
open FineMatrix (toCoord)
variable {g : G}

theorem coordinate_real (i : Fin n) {x : Coord n}
    (he : F.inl x = (D.act g).val (F.inl (Pi.single i 1))) :
    ∀ k, (x k).im = 0 := by
  have hs : star (Pi.single i 1 : Coord n) = Pi.single i 1 := by
    ext k
    simp [Pi.single_apply]
  have hx : F.inl (star x) = F.inl x := by
    rw [← F.real,he,(D.act g).property.2,F.real,hs]
  have ht : star x = x := Function.LeftInverse.injective F.section_ hx
  exact fun k ↦ Complex.conj_eq_iff_im.mp (congrFun ht k)

theorem read_column (hg : Preserves D F e g) (i : Fin n) :
    (D.act g).val (F.inl (Pi.single i 1)) =
      F.inl (fun k ↦ (D.realBlock F e g (e k) (e i) : ℂ)) ∧
    ∀ k, slot (e i) < slot (e k) → D.realBlock F e g (e k) (e i) = 0 := by
  obtain ⟨x,hx,he⟩ := hg _ _ (contains F e i)
  have hm := D.matrix_apply F g (Pi.single i 1)
  rw [← he,F.section_,Matrix.mulVec_single] at hm
  have hm' (k : Fin n) : D.matrix F g k i = x k := by
    have ht : D.matrix F g k i * 1 = x k := congrFun hm k
    rwa [mul_one] at ht
  have ht (k : Fin n) : D.realBlock F e g (e k) (e i) = (x k).re := by
    simp [FineMatrix.Model.realBlock,hm']
  constructor
  · rw [← he]
    apply congrArg F.inl
    funext k
    rw [ht]
    exact Complex.ext rfl ((coordinate_real i he k).trans (Complex.ofReal_im _).symm)
  intro k hk
  rw [ht,hx k hk]
  rfl

theorem vanishes (hg : Preserves D F e g) {i j : Slots b} (hlt : slot j < slot i) :
    D.realBlock F e g i j = 0 := by
  obtain ⟨k,rfl⟩ := e.surjective i
  obtain ⟨l,rfl⟩ := e.surjective j
  exact (read_column hg l).2 k hlt

theorem flag (hg : Preserves D F e g) : D.Flag F e g := by
  constructor
  · have ht : (D.act g).val.toLinearMap.comp F.inl =
        F.inl.comp (toCoord e (D.realBlock F e g)).mulVecLin := by
      apply (Pi.basisFun ℂ (Fin n)).ext
      intro i
      rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        Matrix.mulVecLin_apply,Matrix.mulVec_single]
      rw [MulOpposite.op_one,one_smul]
      exact (read_column hg i).1
    exact LinearMap.congr_fun ht
  intro i j hij
  exact vanishes hg (Prod.Lex.left _ _ hij)

end BMSZ.Theory.PrincipalFlag
