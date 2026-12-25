import CombUnipotent.CountingProof.OddPatch

/-! # Erasing or inserting one selected pair at any position -/

namespace DualPart.OddSwap.Exchange

open Chain

variable {p q p' q' : ℕ → ℕ} {k X Y : ℕ} {A : Chain}
  {P Q P' Q' : YoungDiagram}

def erase (_ : Exchange p q p' q' k X Y) (A : Chain) :=
  A.patch k ((A.window k).erase X Y (A.edge q k))

def insert (_ : Exchange p q p' q' k X Y) (A : Chain) :=
  A.patch k ((A.window k).insert X Y)

theorem small_src (r : Exchange p q p' q' k X Y) (h : A.Valid p q) :
    (A.edge q k).Small Y := edge_small h r.afterP r.afterQ

theorem small_dst (r : Exchange p q p' q' k X Y) (h : A.Valid p' q') :
    (A.edge q' k).Small Y := by
  apply edge_small h
  · rw [r.toFixed.left _ (by omega)]; exact r.afterP
  · rw [r.toFixed.right _ (by omega)]; exact r.afterQ

theorem erase_valid (r : Exchange p q p' q' k X Y) (h : A.Valid p q) :
    (r.erase A).Valid p' q' := by
  apply patch_valid h r.toFixed r.dstP r.prev Window.same_erase
  rw [r.dstQ]
  exact Window.fits_erase r.lt (r.small_src h) (fits_window h r.srcP r.srcQ)

theorem insert_valid (r : Exchange p q p' q' k X Y) (h : A.Valid p' q') :
    (r.insert A).Valid p q := by
  have hl (j : ℕ) (hj : k = j+1) : X ≤ q' j := by
    rw [r.toFixed.right _ (by omega)]
    exact r.prev j hj
  have he := r.small_dst h
  have hw := fits_window h r.dstP r.dstQ
  apply patch_valid h r.toFixed.symm r.srcP hl (Window.same_insert r.lt he hw)
  rw [r.srcQ]
  exact Window.fits_insert r.lt he hw

theorem insert_erase (r : Exchange p q p' q' k X Y) (h : A.Valid p q) :
    r.insert (r.erase A) = A := by
  rw [insert,erase,window_patch,patch_patch,
    Window.insert_erase r.lt (r.small_src h) (fits_window h r.srcP r.srcQ),patch_window]

theorem erase_insert (r : Exchange p q p' q' k X Y) (h : A.Valid p' q') :
    r.erase (r.insert A) = A := by
  rw [erase,insert,window_patch,patch_patch,edge_patch r.toFixed.symm,
    Window.erase_insert r.lt (r.small_dst h) (fits_window h r.dstP r.dstQ),patch_window]

theorem erase_bound (r : Exchange p q p' q' k X Y) {m : ℕ}
    (h : A.t 0 ≤ m) (hm : k = 0 → X ≤ m) : (r.erase A).t 0 ≤ m :=
  patch_bound Window.same_erase h hm

theorem insert_bound (r : Exchange p q p' q' k X Y) (hv : A.Valid p' q') {m : ℕ}
    (h : A.t 0 ≤ m) (hm : k = 0 → X ≤ m) : (r.insert A).t 0 ≤ m :=
  patch_bound (Window.same_insert r.lt (r.small_dst hv) (fits_window hv r.dstP r.dstQ)) h hm

def onD (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y) :
    Diagrams P Q ≃ Diagrams P' Q' where
  toFun a := ⟨r.erase a.val,r.erase_valid a.property⟩
  invFun a := ⟨r.insert a.val,r.insert_valid a.property⟩
  left_inv a := Subtype.ext (r.insert_erase a.property)
  right_inv a := Subtype.ext (r.erase_insert a.property)

def equivD (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y) :
    PBPSet .D P Q ≃ PBPSet .D P' Q' :=
  ((dEquiv P Q).trans r.onD).trans (dEquiv P' Q').symm

def onC (r : Exchange P.colLen (fun i ↦ Q.colLen (i+1)) P'.colLen
    (fun i ↦ Q'.colLen (i+1)) k X Y) (he : Q'.colLen 0 = Q.colLen 0)
    (hm : k = 0 → X ≤ Q.colLen 0) :
    Symplectic P Q ≃ Symplectic P' Q' where
  toFun a := ⟨r.erase a.val,r.erase_valid a.property.1,
    by rw [he]; exact r.erase_bound a.property.2 hm⟩
  invFun a := ⟨r.insert a.val,r.insert_valid a.property.1,
    r.insert_bound a.property.1 (a.property.2.trans he.le) hm⟩
  left_inv a := Subtype.ext (r.insert_erase a.property.1)
  right_inv a := Subtype.ext (r.erase_insert a.property.1)

def equivC (r : Exchange P.colLen (fun i ↦ Q.colLen (i+1)) P'.colLen
    (fun i ↦ Q'.colLen (i+1)) k X Y) (he : Q'.colLen 0 = Q.colLen 0)
    (hm : k = 0 → X ≤ Q.colLen 0) :
    PBPSet .C P Q ≃ PBPSet .C P' Q' :=
  ((cEquiv P Q).trans (r.onC he hm)).trans (cEquiv P' Q').symm

end DualPart.OddSwap.Exchange
