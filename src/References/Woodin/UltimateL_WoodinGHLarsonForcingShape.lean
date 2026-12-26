import UltimateL_WoodinGHLarsonAtomBounds
import UltimateL_WoodinGHLarsonVariableWitness

/-! The order and dense-open laws in §9.1, stated both directly for
the actual forcing code and as finite laws of the atom chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonForcingShape (w X P Q B τ : M.Domain) : Prop where
  condition : M.MemberSubset P X
  orderBound : ∀ p r, Rd_entry_d p r Q → M.mem p P ∧ M.mem r P
  reflexive : ∀ p, M.mem p P → Rd_entry_d p p Q
  transitive : ∀ p r s, Rd_entry_d p r Q → Rd_entry_d r s Q → Rd_entry_d p s Q
  antisymm : ∀ p r, Rd_entry_d p r Q → Rd_entry_d r p Q → p=r
  index : ∀ i C, Rd_entry_d i C B → M.mem i X
  rowSubset : ∀ i C, Rd_entry_d i C B → M.MemberSubset C P
  dense : ∀ i C, Rd_entry_d i C B → ∀ p, M.mem p P → ∃ r, M.mem r C ∧ Rd_entry_d r p Q
  openRow : ∀ i C, Rd_entry_d i C B → ∀ p r, M.mem p C → Rd_entry_d r p Q → M.mem r C
  nameBound : ∀ p n m, GhLarsonNamePair τ p n m → M.mem p P ∧ M.mem n w ∧ M.mem m w
  nameOpen : ∀ p r n m, GhLarsonNamePair τ p n m → Rd_entry_d r p Q → GhLarsonNamePair τ r n m
  nameSingle : ∀ p n m m', GhLarsonNamePair τ p n m → GhLarsonNamePair τ p n m' → m=m'

structure GhLarsonAtomicShape (A F pc bc oc hc : M.Domain)
    (R : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  arena : ∀ k a b, R k a b → M.mem a A ∧ M.mem b A
  bounds : GhLarsonAtomBounds F pc bc oc hc R
  reflexive : ∀ p, R pc p p → R oc p p
  transitive : ∀ p r s, R oc p r → R oc r s → R oc p s
  antisymm : ∀ p r, R oc p r → R oc r p → p=r
  dense : ∀ i p, R bc i i → R pc p p → ∃ r, R hc i r ∧ R oc r p
  openRow : ∀ i p r, R hc i p → R oc r p → R hc i r
  nameOpen : ∀ n m k p r, GhLarsonDigitLabel F n m k → R k p p → R oc r p → R k r r
  nameSingle : ∀ n m m' k k' p, GhLarsonDigitLabel F n m k → GhLarsonDigitLabel F n m' k' →
    R k p p → R k' p p → m=m'

theorem GhLarsonAtomLabels.digit_bounds {w T F pc bc oc hc n m k : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc) (label : GhLarsonDigitLabel F n m k) :
    M.mem n w ∧ M.mem m w ∧ M.mem k w := by
  obtain ⟨t,tn,tk⟩ := label
  obtain ⟨i,iw,j,jw,tij⟩ := (S.product t).mp (S.fn.bound_l tk).1
  obtain ⟨rfl,rfl⟩ := J.injective tn tij
  exact ⟨iw,jw,(S.fn.bound_l tk).2⟩

include Z in
theorem gh_larson_atomic_of_forcing_shape
    {w T F pc bc oc hc V PL QL BL TL L d A P Q B τ : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (inside : ∀ k a b, GhSliceLocalRel L d k a b → M.mem a A ∧ M.mem b A)
    (dA : Rd_entry_d d A V) (dP : Rd_entry_d d P PL) (dQ : Rd_entry_d d Q QL)
    (dB : Rd_entry_d d B BL) (dt : Rd_entry_d d τ TL)
    (BF : M.IsSetFunction J B)
    (shape : GhLarsonForcingShape w A P Q B τ) :
    GhLarsonAtomicShape A F pc bc oc hc (GhSliceLocalRel L d) := by
  let view := gh_larson_local_atomic_view Z S raw dA dP dQ dB dt shape.condition BF (by
    intro p n m h
    exact (shape.nameBound p n m h).2)
  have flags {p} (a : GhSliceLocalRel L d pc p p) : M.mem p P :=
    (view.condition p (inside pc p p a).1).mpr a
  have order {p r} (a : GhSliceLocalRel L d oc p r) : Rd_entry_d p r Q :=
    (view.order p r (inside oc p r a).1 (inside oc p r a).2).mpr a
  have back {p r} (a : Rd_entry_d p r Q) : GhSliceLocalRel L d oc p r :=
    let h := shape.orderBound p r a
    (view.order p r (shape.condition p h.1) (shape.condition r h.2)).mp a
  have value {n m k p} (l : GhLarsonDigitLabel F n m k)
      (h : GhSliceLocalRel L d k p p) : GhLarsonNamePair τ p n m := by
    obtain ⟨nw,mw,_⟩ := GhLarsonAtomLabels.digit_bounds Z S l
    obtain ⟨j,jp,jk⟩ := l
    exact (view.value p n m j k (inside k p p h).1 nw mw jp jk).mpr h
  have row {i p} (hit : GhSliceLocalRel L d hc i p) : ∃ C, Rd_entry_d i C B ∧ M.mem p C := by
    obtain ⟨ix,px⟩ := inside hc i p hit
    exact (GhLarsonAtomLabels.raw_hit Z S).mp
      ((raw d hc A P Q B τ S.hcMem dA dP dQ dB dt i p).mp hit).2.2
  refine ⟨inside,gh_larson_local_atom_bounds Z S raw dA dP dQ dB dt
    shape.orderBound (fun i p C iC cp => shape.rowSubset i C iC p cp)
    (fun p n m h => (shape.nameBound p n m h).1),?_,?_,?_,?_,?_,?_,?_⟩
  · intro p h
    exact back (shape.reflexive p (flags h))
  · intro p r s pr rs
    exact back (shape.transitive p r s (order pr) (order rs))
  · intro p r pr rp
    exact shape.antisymm p r (order pr) (order rp)
  · intro i p ii pp
    obtain ⟨C,iC⟩ := (view.denseIndex i (inside bc i i ii).1).mpr ii
    obtain ⟨r,rc,rp⟩ := shape.dense i C iC p (flags pp)
    have ra := shape.condition r (shape.rowSubset i C iC r rc)
    exact ⟨r,(view.row i r C (shape.index i C iC) ra iC).mp rc, back rp⟩
  · intro i p r ip rp
    obtain ⟨C,iC,pC⟩ := row ip
    exact (view.row i r C (shape.index i C iC) (inside oc r p rp).1 iC).mp
      (shape.openRow i C iC p r pC (order rp))
  · intro n m k p r lab dp rp
    obtain ⟨nw,mw,_⟩ := GhLarsonAtomLabels.digit_bounds Z S lab
    obtain ⟨j,jp,jk⟩ := lab
    exact (view.value r n m j k (inside oc r p rp).1 nw mw jp jk).mp
      (shape.nameOpen p r n m (value ⟨j,jp,jk⟩ dp) (order rp))
  · intro n m m' k k' p l l' g g'
    exact shape.nameSingle p n m m' (value l g) (value l' g')

include Z in
theorem gh_larson_decoded_forcing_shape
    {w T X F G pc bc oc hc P I Q B τ W : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (C : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (L : GhLarsonAtomicShape X F pc bc oc hc (GhSliceGlobalRel G)) :
    GhLarsonForcingShape w X P Q B τ := by
  have view := GhLarsonDecodedAtoms.atomic_view Z C S.fn
  have ord {p r} (h : Rd_entry_d p r Q) : GhSliceGlobalRel G oc p r := ((C.order p r).mp h).2.2
  have back {p r} (h : GhSliceGlobalRel G oc p r) : Rd_entry_d p r Q :=
    let t := L.arena oc p r h
    (C.order p r).mpr ⟨t.1,t.2,h⟩
  refine ⟨view.condSubset,C.order_on_conditions L.bounds,?_,?_,?_,?_,C.dense_subsets L.bounds,?_,?_,
    C.name_on_conditions L.bounds,?_,?_⟩
  · intro p h
    exact back (L.reflexive p ((C.conditions p).mp h).2)
  · intro p r s pr rs
    exact back (L.transitive p r s (ord pr) (ord rs))
  · intro p r pr rp
    exact L.antisymm p r (ord pr) (ord rp)
  · intro i R iR
    exact ((C.indices i).mp ((C.row i R).mp iR).1).1
  · intro i R iR p pp
    obtain ⟨_,ii⟩ := (C.indices i).mp ((C.row i R).mp iR).1
    obtain ⟨r,ir,rp⟩ := L.dense i p ii ((C.conditions p).mp pp).2
    exact ⟨r,(((C.row i R).mp iR).2 r).mpr ⟨(L.arena hc i r ir).2,ir⟩,back rp⟩
  · intro i R iR p r pR rp
    have ir := L.openRow i p r ((((C.row i R).mp iR).2 p).mp pR).2 (ord rp)
    exact (((C.row i R).mp iR).2 r).mpr ⟨(L.arena hc i r ir).2,ir⟩
  · intro p r n m h rp
    obtain ⟨_,nw,mw,k,kw,lab,dp⟩ := (C.digit p n m).mp h
    have dr := L.nameOpen n m k p r lab dp (ord rp)
    exact (C.digit r n m).mpr ⟨(L.arena k r r dr).1,nw,mw,k,kw,lab,dr⟩
  · intro p n m m' u v
    obtain ⟨_,_,_,k,_,l,dp⟩ := (C.digit p n m).mp u
    obtain ⟨_,_,_,k',_,l',dp'⟩ := (C.digit p n m').mp v
    exact L.nameSingle n m m' k k' p l l' dp dp'

#print axioms gh_larson_atomic_of_forcing_shape
#print axioms gh_larson_decoded_forcing_shape
end UltimateL.Intro.RankMarker
