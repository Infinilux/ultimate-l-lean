import UltimateL_WoodinGHSteelJointRealUnion
import UltimateL_WoodinGHLarsonWellorderDecode
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.Arithmetic.PowerSet

/-! Countable masks on ground ordinals admit actual finite real codes.
This is needed to replace a small preliminary generic by real
parameters in the symmetric extension's defining HOD class. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
private theorem gh_subset_as_real {w o one B : M.Domain}
    (ho : M.mem o w) (hone : M.mem one w) (ne : o ≠ one)
    (sub : M.MemberSubset B w) :
    ∃ a, Fn0_d w w a ∧ ∀ i, M.mem i B ↔ Rd_entry_d i one a := by
  obtainₛ (point) a,fn,read := ⟪i ∈ w ↦ j ∈ w |
    (i ∈ B ∧ j = one) ∨ (i ∉ B ∧ j = o)⟫ using I
  case value =>
    intro i iw
    by_cases h : M.mem i B
    · exact ⟨one,hone,Or.inl ⟨h,rfl⟩,fun j hj => hj.elim (fun a => a.2.symm) (fun a => (a.1 h).elim)⟩
    · exact ⟨o,ho,Or.inr ⟨h,rfl⟩,fun j hj => hj.elim (fun a => (h a.1).elim) (fun a => a.2.symm)⟩
  refine ⟨a,fn0_of_function_l (ZF.modelsKP Z) fn,fun i => ?_⟩
  exact ⟨fun ib => (read i one).mpr ⟨sub i ib,Or.inl ⟨ib,rfl⟩⟩,
    fun edge => ((read i one).mp edge).2.elim And.left (fun h => (ne h.2.symm).elim)⟩

/-- Given the fixed natural-pair address table p and three Baire real
codes a,r,m, the stored ordinal subset B is read by the native
wellorder collapse of the carrier a and order r. The mask m
specifies which resulting ordinal indices belong to B. -/
structure GhOrdinalMaskCode (w κ p one a r m B : M.Domain) : Prop where
  carrier : M.MemberSubset B κ
  packed : ∃ A W f, M.MemberSubset A w ∧
    (∀ n, M.mem n A ↔ Rd_entry_d n one a) ∧
    M.IsSetRelationOn I W A ∧
    (∀ i j, Rd_entry_d i j W ↔
      ∃ q n, KPair_d M q i j ∧ Rd_entry_d q n p ∧ Rd_entry_d n one r) ∧
    GhLarsonOrderEnumeration Z A W κ f ∧
    ∀ η, M.mem η B ↔ ∃ n, Rd_entry_d η n f ∧ Rd_entry_d n one m

/-- Actual construction: choose an injection of the ordinal into ω,
encode its image, the transported membership order and the marked
fiber as real functions. Every code is a concrete member of the
model's real space, rather than an external enumeration. -/
theorem gh_countable_ordinal_mask_code {w κ P p o one B f : M.Domain}
    (ho : M.mem o w) (hone : M.mem one w) (ne : o ≠ one)
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset B κ)
    (prod : M.IsCartesianProduct I P w w)
    (pair : M.IsSetInjectionFromTo I p P w)
    (inj : M.IsSetInjectionFromTo I f κ w) :
    ∃ a r m, Fn0_d w w a ∧ Fn0_d w w r ∧ Fn0_d w w m ∧
      GhOrdinalMaskCode Z w κ p one a r m B := by
  obtainₛ A,aa := ⟪n ∈ w | ∃ η ∈ κ, rd_entry0_sat_l(η,n,f)⟫
  have fr : M.IsSetBijectionFromTo I f κ A := by
    refine ⟨⟨⟨inj.1.1,inj.1.2.1,?_⟩,inj.2⟩,?_⟩
    · intro η hη
      obtain ⟨n,nw,en⟩ := inj.1.2.2 η hη
      exact ⟨n,(aa n).mpr ⟨nw,η,hη,en⟩,en⟩
    · intro n na
      exact ((aa n).mp na).2
  obtain ⟨W,typed,_,enum,read⟩ := gh_larson_encode_enumeration_as_wellorder Z ord fr
  obtainₛ D,dd := ⟪n ∈ w | ∃ η ∈ B, rd_entry0_sat_l(η,n,f)⟫
  obtainₛ S,ss := ⟪n ∈ w | ∃ q ∈ W, rd_entry0_sat_l(q,n,p)⟫
  obtain ⟨a,fa,am⟩ := gh_subset_as_real Z ho hone ne (fun n na => ((aa n).mp na).1)
  obtain ⟨r,frr,rm⟩ := gh_subset_as_real Z ho hone ne (fun n ns => ((ss n).mp ns).1)
  obtain ⟨m,fm,mm⟩ := gh_subset_as_real Z ho hone ne (fun n nd => ((dd n).mp nd).1)
  refine ⟨a,r,m,fa,frr,fm,sub,A,W,f,(fun n na => ((aa n).mp na).1),am,typed,?_,enum,?_⟩
  · intro i j
    constructor
    · intro ij
      obtain ⟨q,pairij,qw⟩ := ij
      have ij : Rd_entry_d i j W := ⟨q,pairij,qw⟩
      have ijA := typed.2 i j ij
      have qP := (prod q).mpr ⟨i,((aa i).mp ijA.1).1,j,((aa j).mp ijA.2).1,pairij⟩
      obtain ⟨n,nw,qn⟩ := pair.1.2.2 q qP
      exact ⟨q,n,pairij,qn,(rm n).mp ((ss n).mpr ⟨nw,q,qw,qn⟩)⟩
    · rintro ⟨q,n,qp,qn,bit⟩
      obtain ⟨_,v,vW,vn⟩ := (ss n).mp ((rm n).mpr bit)
      have e : v = q := pair.2 v q n vn qn
      exact ⟨q,qp,e ▸ vW⟩
  · intro η
    constructor
    · intro ηB
      obtain ⟨n,nw,ηn⟩ := inj.1.2.2 η (sub η ηB)
      exact ⟨n,ηn,(mm n).mp ((dd n).mpr ⟨nw,η,ηB,ηn⟩)⟩
    · rintro ⟨n,ηn,bit⟩
      obtain ⟨_,ξ,ξB,ξn⟩ := (dd n).mp ((mm n).mpr bit)
      exact inj.2 ξ η n ξn ηn ▸ ξB

/-- The same three reals determine a unique ordinal mask. The
wellorder and its enumeration may be recomputed; their actual
native ordinal collapse is unique. -/
theorem gh_countable_ordinal_mask_unique {w κ p one a r m B B' : M.Domain}
    (l : GhOrdinalMaskCode Z w κ p one a r m B)
    (r' : GhOrdinalMaskCode Z w κ p one a r m B') : B = B' := by
  obtain ⟨A,W,f,as,ar,typed,wr,enum,br⟩ := l.packed
  obtain ⟨A',W',f',as',ar',typed',wr',enum',br'⟩ := r'.packed
  have eA := Z.1.eq_of_same_members A A' (fun n => (ar n).trans (ar' n).symm)
  subst A'
  have eW := typed.1.eq_of_pairMember_iff Z.1 typed'.1 (fun i j => (wr i j).trans (wr' i j).symm)
  subst W'
  have well := gh_larson_order_enumeration_wellorder Z typed.1 enum
  have ef := (gh_larson_decode_order_enumeration_unique Z well enum enum').2
  subst f'
  exact Z.1.eq_of_same_members B B' (fun η => (br η).trans (br' η).symm)

#print axioms gh_countable_ordinal_mask_code
#print axioms gh_countable_ordinal_mask_unique

/-- Literal stage codes stay correct in every full image of that
stage. In particular the ordinal collapse used in the final
extension reads the same ground mask, not just an isomorphic one. -/
theorem gh_ordinal_mask_code_image
    {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N)
    {w κ P p one a r m B : M.Domain}
    (prod : M.IsCartesianProduct I P w w)
    (pair : M.IsSetInjectionFromTo I p P w)
    (af : Fn0_d w w a) (rf : Fn0_d w w r) (mf : Fn0_d w w m)
    (code : GhOrdinalMaskCode Z w κ p one a r m B) :
    GhOrdinalMaskCode ZN (e.map w) (e.map κ) (e.map p) (e.map one)
      (e.map a) (e.map r) (e.map m) (e.map B) := by
  let J := kp_pair_l (ZF.modelsKP ZN)
  have ent i n R := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 i n R
  have rows {R : M.Domain} (rel : M.IsSetRelation I R) {x y} :
      Rd_entry_d x y (e.map R) → ∃ i j, Rd_entry_d i j R ∧ e.map i = x ∧ e.map j = y :=
    fun h => (image_entries_l e.map e.full rel x y).mp h
  have relA := (fn0_function_l (ZF.modelsKP Z) af).1.1
  have relR := (fn0_function_l (ZF.modelsKP Z) rf).1.1
  have relM := (fn0_function_l (ZF.modelsKP Z) mf).1.1
  obtain ⟨A,W,f,aw,ar,typed,wr,enum,br⟩ := code.packed
  have enum' := gh_larson_order_enumeration_image Z ZN e enum
  have wrel : N.IsSetRelation J (e.map W) := fun q hq => by
    obtain ⟨p,hp,rfl⟩ := (e.full W q).mp hq
    obtain ⟨a,b,ab⟩ := typed.1 p hp
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
  have typed' : N.IsSetRelationOn J (e.map W) (e.map A) :=
    ⟨wrel,fun x y xy => by
      obtain ⟨i,j,ij,rfl,rfl⟩ := rows typed.1 xy
      exact ⟨e.mem.mpr (typed.2 i j ij).1,e.mem.mpr (typed.2 i j ij).2⟩⟩
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr code.carrier,e.map A,e.map W,e.map f,
    (image_subset_iff_l e.map e.inj e.full).mpr aw,?_,typed',?_,enum',?_⟩
  · intro n
    constructor
    · intro na
      obtain ⟨i,ia,rfl⟩ := (e.full A n).mp na
      exact (ent i one a).mp ((ar i).mp ia)
    · intro bit
      obtain ⟨i,j,ij,rfl,ej⟩ := rows relA bit
      have eq := e.inj ej
      exact e.mem.mpr ((ar i).mpr (eq ▸ ij))
  · intro x y
    constructor
    · intro xy
      obtain ⟨i,j,ij,rfl,rfl⟩ := rows typed.1 xy
      obtain ⟨q,n,qn,qp,bit⟩ := (wr i j).mp ij
      exact ⟨e.map q,e.map n,image_kpair_l e.map e.full qn,(ent q n p).mp qp,(ent n one r).mp bit⟩
    · rintro ⟨q,n,qp,qn,bit⟩
      obtain ⟨t,i,ti,rfl,rfl⟩ := rows pair.1.1.1 qn
      obtain ⟨x',_,y',_,tp⟩ := (prod t).mp (pair.1.input_mem_of_pairMember ti)
      obtain ⟨rfl,rfl⟩ := J.injective qp (image_kpair_l e.map e.full tp)
      exact (ent x' y' W).mp ((wr x' y').mpr ⟨t,i,tp,ti,(ent i one r).mpr bit⟩)
  · intro η
    constructor
    · intro ηB
      obtain ⟨i,ib,rfl⟩ := (e.full B η).mp ηB
      obtain ⟨n,in',mn⟩ := (br i).mp ib
      exact ⟨e.map n,(ent i n f).mp in',(ent n one m).mp mn⟩
    · rintro ⟨n,en,bit⟩
      obtain ⟨i,k,ik,rfl,rfl⟩ := rows enum.bijective.1.1.1.1 en
      exact e.mem.mpr ((br i).mpr ⟨k,ik,(ent k one m).mpr bit⟩)

#print axioms gh_ordinal_mask_code_image

/-- A true first-order formula for the mask readout. It is not a
predicate on external codes: all quantification ranges over sets in
the current ZF structure. -/
set_predicate GhOrdinalMaskFormula / ghOrdinalMaskFormula_m (w κ p one a r m B) in M using I, Z.1 :=
  ⟪B ⊆ κ ∧ ∃ A W f, A ⊆ w ∧
    (∀ n, n ∈ A ↔ rd_entry0_sat_l(n,one,a)) ∧
    Formula.satisfies_isRelation_iff(W) ∧
    (∀ i j, rd_entry0_sat_l(i,j,W) → i ∈ A ∧ j ∈ A) ∧
    (∀ i j, rd_entry0_sat_l(i,j,W) ↔
      ∃ q n, kpair0_sat_l(q,i,j) ∧ rd_entry0_sat_l(q,n,p) ∧ rd_entry0_sat_l(n,one,r)) ∧
    Formula.satisfies_isOrdinal_iff(κ) ∧
    Formula.satisfies_isBijectionFromTo_iff(f,κ,A) ∧
    (∀ i x j y, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) →
      (rd_entry0_sat_l(x,y,W) ↔ i ∈ j)) ∧
    ∀ η, η ∈ B ↔ ∃ n, rd_entry0_sat_l(η,n,f) ∧ rd_entry0_sat_l(n,one,m)⟫

theorem gh_ordinal_mask_formula_iff {w κ p one a r m B : M.Domain} :
    GhOrdinalMaskFormula Z w κ p one a r m B ↔ GhOrdinalMaskCode Z w κ p one a r m B := by
  constructor
  · rintro ⟨sub,A,W,f,aw,ar,rel,typed,wr,ord,bij,ordered,br⟩
    exact ⟨sub,A,W,f,aw,ar,⟨rel,typed⟩,wr,⟨ord,bij,ordered⟩,br⟩
  · rintro ⟨sub,A,W,f,aw,ar,⟨rel,typed⟩,wr,⟨ord,bij,ordered⟩,br⟩
    exact ⟨sub,A,W,f,aw,ar,rel,typed,wr,ord,bij,ordered,br⟩

#print axioms gh_ordinal_mask_formula_iff

include Z in
private theorem gh_filter_mask {H Q f κ : M.Domain}
    (sub : M.MemberSubset H Q) (inj : M.IsSetInjectionFromTo I f Q κ) :
    ∃ B, M.MemberSubset B κ ∧ ∀ x, M.mem x H ↔
      M.mem x Q ∧ ∃ η, Rd_entry_d x η f ∧ M.mem η B := by
  obtainₛ B,read := ⟪η ∈ κ | ∃ x ∈ H, rd_entry0_sat_l(x,η,f)⟫
  refine ⟨B,(fun η h => ((read η).mp h).1),fun x => ⟨?_,?_⟩⟩
  · intro xH
    obtain ⟨η,ηκ,xη⟩ := inj.1.2.2 x (sub x xH)
    exact ⟨sub x xH,η,xη,(read η).mpr ⟨ηκ,x,xH,xη⟩⟩
  · rintro ⟨xQ,η,xη,hη⟩
    obtain ⟨_,v,vH,vη⟩ := (read η).mp hη
    exact inj.2 v x η vη xη ▸ vH

/-- Explicit first-order recovery of the actual small generic filter
from three real codes and the original ground numbering. -/
set_predicate GhGenericMaskRead / ghGenericMaskRead_m (w κ p one a r m Q t H) in M using I, Z, Z.1 :=
  ⟪∃ B, GhOrdinalMaskFormula(w,κ,p,one,a,r,m,B) ∧
    ∀ x, x ∈ H ↔ x ∈ Q ∧ ∃ η, rd_entry0_sat_l(x,η,t) ∧ η ∈ B⟫

include Z in
theorem gh_generic_mask_read_unique {w κ p one a r m Q t H H' : M.Domain}
    (h : GhGenericMaskRead Z w κ p one a r m Q t H)
    (h' : GhGenericMaskRead Z w κ p one a r m Q t H') : H = H' := by
  obtain ⟨B,b,read⟩ := h
  obtain ⟨B',b',read'⟩ := h'
  have eq := gh_countable_ordinal_mask_unique Z (gh_ordinal_mask_formula_iff Z |>.mp b)
    (gh_ordinal_mask_formula_iff Z |>.mp b')
  subst B'
  exact Z.1.eq_of_same_members H H' (fun x => (read x).trans (read' x).symm)

#print axioms gh_generic_mask_read_unique

local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- The preliminary generic filter itself has actual real parameters
in the new symmetric extension. The fixed old ground numbering of Q
has size at most the first collapse alphabet. All three readout
reals are constructed inside that first prefix, and their unique
first-order readout in the full fresh extension is the same filter. -/
theorem gh_small_generic_symmetric_real_code
    {w A P R W Q T b κ o one : M.Domain}
    (hw : M.IsOmega w) (ho : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (hone : M.mem one w) (suc : M.SuccessorOf one o)
    (ord : M.IsOrdinal κ) (inh : ∃ i, M.mem i κ)
    (heights : M.IsSetFunctionFromTo I A w W) (row : Entry_d M o κ A)
    (size : M.CardinalLessOrEqual I Q κ)
    (O : Cond_order_d M Q T Q)
    (product : Fp_product_d Z w A P R)
    {g} (hg : Generic_d M Q T Q g) (gb : g b)
    (j : M.Domain → (ext M Z Q T Q g).Domain)
    (ji : Function.Injective j) (jf : ∀ a y, (ext M Z Q T Q g).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q g t (j a))
    {K} (k : Generic_d (ext M Z Q T Q g) (j P) (j R) (j P) K)
    {r'} (name' : Rp_name_d (preserves_zf_l O Z hg) (j w) (j A) (j P) r') :
    let E := ext M Z Q T Q g
    let ZE := preserves_zf_l O Z hg
    let Y := ext E ZE (j P) (j R) (j P) K
    ∃ H : E.Domain, (∀ x, E.mem x H ↔ ∃ p, g p ∧ j p = x) ∧
      ∃ v : FullMap E Y, (∀ a, Gval_d E (j P) (j R) (j P) K a (v.map a)) ∧
      ∃ p t : M.Domain, ∃ X a r m : Y.Domain, Qval_d E (j P) (j R) (j P) K r' X ∧
        Y.mem a X ∧ Y.mem r X ∧ Y.mem m X ∧
        GhGenericMaskRead (preserves_zf_l ((product.ground_image_l Z ZE j ji jf hw
          (image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) hw) heights).order_l ZE) ZE k)
          (v.map (j w)) (v.map (j κ)) (v.map (j p)) (v.map (j one)) a r m
          (v.map (j Q)) (v.map (j t)) (v.map H) := by
  dsimp only
  let E := ext M Z Q T Q g
  let ZE := preserves_zf_l O Z hg
  let Y := ext E ZE (j P) (j R) (j P) K
  have omega : E.IsOmega (j w) := image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) hw
  have hE : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (j A) (j w) (j W) :=
    image_function_l j ji jf heights
  have p' := product.ground_image_l Z ZE j ji jf hw omega heights
  have ZY : Y.Models ZF := preserves_zf_l (p'.order_l ZE) ZE k
  have jg a := (gval_check_map_l O Z hg gb j checks a (j a)).mpr rfl
  obtain ⟨H,hH,_⟩ := hg.value_set_l Z O j jg
  have subH : E.MemberSubset H (j Q) := by
    intro x hx
    obtain ⟨q,gq,rfl⟩ := (hH x).mp hx
    exact (image_member_l j ji jf).mpr (hg.proper q gq).1
  obtainₛ PP,pp := ⟪w × w⟫ using I
  have idw : M.CardinalLessOrEqual I w w := ZF.exists_inclusionInjection Z I (fun _ h => h)
  obtain ⟨p,pi⟩ := ZF.countable_product_l I Z hw idw idw pp
  obtain ⟨t,ti⟩ := size
  have ppE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j ji jf pp
  have piE := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j ji jf pi
  have tiE := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j ji jf ti
  obtain ⟨C,S,d,stage⟩ := product.stage_l Z hw hone heights
  have st := stage.ground_image_l Z ZE j ji jf hw omega heights hone
  let L := fun p => E.mem p (j C) ∧ K p
  let D := ext E ZE (j C) (j S) (j C) L
  let OD := st.stage.order_l ZE
  have hOne := (image_member_l j ji jf).mpr hone
  have hZero := (image_member_l j ji jf).mpr ho
  obtain_dep ⟨small,e,ei,ef,keep,base⟩ := st.stage.extension_l ZE p' omega hOne hE k
  have ZD : D.Models ZF := preserves_zf_l OD ZE small
  let em : FullMap D Y := ⟨e,ei,ef⟩
  obtain ⟨q,hq⟩ := small.inhabited
  obtain ⟨l,lc,lf,li⟩ := check_map_l OD ZE small hq
  have lg a := (gval_check_map_l OD ZE small hq l lc a (l a)).mpr rfl
  let v : FullMap E Y := ⟨e ∘ l,ei.comp li,image_full_comp_l l e lf ef⟩
  have vg a := base a (l a) (lg a)
  have omegaD : D.IsOmega (l (j w)) := image_omega_kp_l l li lf ZE (ZF.modelsKP ZD) omega
  have sucE := image_successor_l (hEN := ZE.1) j ji jf Z.1 suc
  have rowE := (image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP Z)) ZE.1 o κ A).mp row
  have inhE : ∃ i, E.mem i (j κ) := by obtain ⟨i,hi⟩ := inh; exact ⟨j i,(image_member_l j ji jf).mpr hi⟩
  have cert := st.stage.last_certificate_l ZE omega hZero hOne sucE hE.1 rowE inhE
  obtain ⟨s,sf,so⟩ := cert.value_l ZE OD small hq l li lf lc
  obtain ⟨f,fi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal ZD
    (kp_pair_l (ZF.modelsKP ZD)) (omegaD.isOrdinal (ZF.modelsKP ZD)) sf so
  have ordD : D.IsOrdinal (l (j κ)) := image_ordinal_l l li lf ZE.1
    (fun _ hx => KP.mem_minimal_exists_d (ZF.modelsKP ZD) hx)
    (image_ordinal_l j ji jf Z.1 (fun _ hx => KP.mem_minimal_exists_d (ZF.modelsKP ZE) hx) ord)
  have piD := image_injection_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD)) l li lf piE
  have tiD := image_injection_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD)) l li lf tiE
  have ppD := image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD)) l li lf ppE
  obtain ⟨B,bsub,br⟩ := gh_filter_mask ZD ((image_subset_iff_l l li lf).mpr subH) tiD
  have oD := (image_member_l l li lf).mpr hZero
  have oneD := (image_member_l l li lf).mpr hOne
  have ne : o ≠ one := fun eq => empty o (eq.symm ▸ suc.predecessor_mem)
  obtain ⟨a,r,m,fa,fr,fm,code⟩ :=
    gh_countable_ordinal_mask_code ZD oD oneD (fun eq => ne (ji (li eq))) ordD bsub ppD piD fi
  have codeY := gh_ordinal_mask_code_image ZD ZY em ppD piD fa fr fm code
  obtain ⟨X,vX,read⟩ := name'.value_l ZE omega hE p' k
  have inX (a : D.Domain) (fa : Fn0_d (l (j w)) (l (j w)) a) : Y.mem (e a) X := by
    obtain ⟨τ,nt,va⟩ := value_name_l a
    exact (read (e a)).mpr ⟨j one,j C,j S,j d,hOne,st,l,lg,τ,a,va,keep a τ va,fa⟩
  refine ⟨H,hH,v,vg,p,t,X,e a,e r,e m,vX,inX a fa,inX r fr,inX m fm,e B,
    (gh_ordinal_mask_formula_iff ZY).mpr codeY,fun x => ?_⟩
  change Y.mem x (e (l H)) ↔ Y.mem x (e (l (j Q))) ∧
    ∃ η, Rd_entry_d x η (e (l (j t))) ∧ Y.mem η (e B)
  have ent x y := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP ZD)) ZY.1 x y (l (j t))
  constructor
  · intro xH
    obtain ⟨z,zH,rfl⟩ := (ef (l H) x).mp xH
    obtain ⟨zQ,η,zη,ηB⟩ := (br z).mp zH
    exact ⟨em.mem.mpr zQ,e η,(ent z η).mp zη,em.mem.mpr ηB⟩
  · rintro ⟨xQ,η,xη,ηB⟩
    obtain ⟨z,zQ,rfl⟩ := (ef (l (j Q)) x).mp xQ
    obtain ⟨i,iB,rfl⟩ := (ef B η).mp ηB
    exact em.mem.mpr ((br z).mpr ⟨zQ,i,(ent z i).mpr xη,iB⟩)

#print axioms gh_small_generic_symmetric_real_code

end UltimateL.Intro.RankMarker
