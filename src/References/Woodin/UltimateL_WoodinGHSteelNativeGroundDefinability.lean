import UltimateL_WoodinGHSteelGenericRealCode
import YesMetaZFC.Model.Forcing.Names.SequenceForcing
import YesMetaZFC.SetTheory.Collapse.RelationExistence

/-! Actual name values are first-order definable from the recovered
small generic and the old name. The valuation graph of the entire
old support is first built as one genuine forcing name. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- Actual internal relation of accepted subname entries, including
its support, and a native (not necessarily injective) collapse value. -/
set_predicate GhNativeNameRead / ghNativeNameRead_m (B H S τ y) in M using I, Z.1 :=
  ⟪τ ∈ S ∧ supp_sat_l(B,S) ∧ ∃ R F,
    Formula.satisfies_isRelation_iff(R) ∧
    (∀ u v, rd_entry0_sat_l(u,v,R) ↔ u ∈ S ∧ v ∈ S ∧
      ∃ p ∈ H, entry_sat_l(u,p,v)) ∧ wc_graph0_sat_l(S,R,F) ∧
    rd_entry0_sat_l(τ,y,F)⟫

include Z in
private theorem gh_accepted_name_wf {H S R : M.Domain}
    (read : ∀ u v, Rd_entry_d u v R ↔ M.mem u S ∧ M.mem v S ∧ ∃ p, M.mem p H ∧ Entry_d M u p v) :
    Wf_rel_d S R := by
  intro A _ ne
  obtain ⟨s,sa,min⟩ := entry_min_l Z ne
  exact ⟨s,sa,fun t ta ts => by obtain ⟨_,_,p,_,entry⟩ := (read t s).mp ts; exact min t p entry ta⟩

include Z in
theorem gh_native_name_read_unique {B H S τ y y' : M.Domain}
    (h : GhNativeNameRead Z B H S τ y) (h' : GhNativeNameRead Z B H S τ y') : y=y' := by
  obtain ⟨_,_,R,F,rel,read,graph,entry⟩ := h
  obtain ⟨_,_,R',F',rel',read',graph',entry'⟩ := h'
  have eq := rel.eq_of_pairMember_iff Z.1 rel' (fun u v => (read u v).trans (read' u v).symm)
  subst R'
  exact wc_value_unique_l Z.1 (ZF.separates_l Z) (gh_accepted_name_wf Z read)
    ⟨F,graph,entry⟩ ⟨F',graph',entry'⟩

/-- Native value graph of the original set of subnames: the identity
on the support is assembled into a sequence name, whose evaluation
really contains every name value over the corresponding ground
check. This avoids induction on an externally well-founded model. -/
theorem gh_native_support_value_graph {B R z b S : M.Domain}
    (O : Cond_order_d M B R z) {g} (generic : Generic_d M B R z g) (hb : g b)
    (support : Supp_d M B S)
    (j : M.Domain → (ext M Z B R z g).Domain)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R z g t (j a)) :
    let E := ext M Z B R z g
    ∃ F : E.Domain, E.IsSetRelation (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z generic))) F ∧
      ∀ x y, Rd_entry_d x y F ↔ ∃ s, M.mem s S ∧ j s = x ∧ Qval_d M B R z g s y := by
  obtainₛ (point) f,ff,fr := ⟪i ∈ S ↦ s ∈ S | i = s⟫ using I
  obtain ⟨t,nt⟩ := nseq_exists_l M Z (generic.proper b hb).1 ff
    (fun i s is => ⟨S,ff.output_mem_of_pairMember is,support⟩)
  obtain ⟨F,vF⟩ := name_value_l (R := R) (z := z) (U := g) nt.1
  obtain ⟨rel,read⟩ := nseq_value_l O Z generic (generic.proper b hb).1 nt vF j checks
  refine ⟨F,rel,fun x y => (read x y).trans ?_⟩
  constructor
  · rintro ⟨i,s,is,ji,sy⟩
    obtain ⟨si,eq⟩ := (fr i s).mp is
    exact ⟨i,si,ji,eq.symm ▸ sy⟩
  · rintro ⟨s,ss,js,sy⟩
    exact ⟨s,s,(fr s s).mpr ⟨ss,rfl⟩,js,sy⟩

#print axioms gh_native_name_read_unique
#print axioms gh_native_support_value_graph

/-- The actual quotient valuation graph supplies the internal
collapse value in any later full extension containing the original
ground checks and the actual generic set. This does not assume
external well-foundedness or extra generic name evaluation axioms. -/
theorem gh_native_name_read_from_generic {B R z b S τ : M.Domain}
    (O : Cond_order_d M B R z) {g} (generic : Generic_d M B R z g) (hb : g b)
    (support : Supp_d M B S) (τS : M.mem τ S)
    (j : M.Domain → (ext M Z B R z g).Domain)
    (ji : Function.Injective j) (jf : ∀ a y, (ext M Z B R z g).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R z g t (j a))
    {H : (ext M Z B R z g).Domain} (hH : ∀ x, (ext M Z B R z g).mem x H ↔ ∃ p, g p ∧ j p = x)
    {N : Structure.{u}} (ZN : N.Models ZF) (v : FullMap (ext M Z B R z g) N)
    {x : (ext M Z B R z g).Domain} (value : Qval_d M B R z g τ x) :
    GhNativeNameRead ZN (v.map (j B)) (v.map H) (v.map (j S)) (v.map (j τ)) (v.map x) := by
  let E := ext M Z B R z g
  let ZE := preserves_zf_l O Z generic
  let J := kp_pair_l (ZF.modelsKP ZN)
  let c : FullMap M N := ⟨v.map ∘ j,v.inj.comp ji,image_full_comp_l j v.map jf v.full⟩
  obtain ⟨F,rel,read⟩ := gh_native_support_value_graph Z O generic hb support j checks
  have relImage : N.IsSetRelation J (v.map F) := fun p hp => by
    obtain ⟨q,hq,rfl⟩ := (v.full F p).mp hp
    obtain ⟨u,y,uy⟩ := rel q hq
    exact ⟨v.map u,v.map y,image_kpair_l v.map v.full uy⟩
  have graphRead u y : Rd_entry_d u y (v.map F) ↔
      ∃ s x, M.mem s S ∧ c.map s=u ∧ v.map x=y ∧ Qval_d M B R z g s x := by
    constructor
    · intro uy
      obtain ⟨q,x,qx,rfl,rfl⟩ := (image_entries_l v.map v.full rel u y).mp uy
      obtain ⟨s,ss,sq,sx⟩ := (read q x).mp qx
      exact ⟨s,x,ss,congrArg v.map sq,rfl,sx⟩
    · rintro ⟨s,x,ss,rfl,rfl,sx⟩
      exact (image_entry_iff_l v.map v.inj v.full (KP.exists_pair (ZF.modelsKP ZE)) ZN.1 _ _ F).mp
        ((read (j s) x).mpr ⟨s,ss,rfl,sx⟩)
  have supportN : Supp_d N (c.map B) (c.map S) := by
    intro t tS p pt
    obtain ⟨t₀,tS₀,rfl⟩ := (c.full S t).mp tS
    obtain ⟨q,qt,rfl⟩ := (c.full t₀ p).mp pt
    obtain ⟨a,b,ab,aS,bB⟩ := support t₀ tS₀ q qt
    exact ⟨c.map a,c.map b,image_kpair_l c.map c.full ab,c.mem.mpr aS,c.mem.mpr bB⟩
  have accept s t : (∃ p, N.mem p (v.map H) ∧ Entry_d N (c.map s) p (c.map t)) ↔
      ∃ p, g p ∧ Entry_d M s p t := by
    constructor
    · rintro ⟨p,pH,st⟩
      obtain ⟨q,qH,rfl⟩ := (v.full H p).mp pH
      obtain ⟨b,gb,rfl⟩ := (hH q).mp qH
      exact ⟨b,gb,(image_entry_iff_l c.map c.inj c.full
        (KP.exists_pair (ZF.modelsKP Z)) ZN.1 s b t).mpr st⟩
    · rintro ⟨b,gb,st⟩
      exact ⟨c.map b,v.mem.mpr ((hH (j b)).mpr ⟨b,gb,rfl⟩),
        (image_entry_iff_l c.map c.inj c.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 s b t).mp st⟩
  let SN := c.map S
  let HN := v.map H
  obtainₛ L,lr,rows := ⟪u,t ∈ SN | ∃ p ∈ HN, entry_sat_l(u,p,t)⟫ using J
  refine ⟨c.mem.mpr τS,supportN,L,v.map F,lr.1,rows,⟨relImage,?_⟩,
    (graphRead (c.map τ) (v.map x)).mpr ⟨τ,x,τS,rfl,rfl,value⟩⟩
  intro t y ty
  obtain ⟨t₀,y₀,tS,rfl,rfl,ty₀⟩ := (graphRead t y).mp ty
  refine ⟨c.mem.mpr tS,?_,?_⟩
  · intro s sS st
    obtain ⟨s₀,sS₀,rfl⟩ := (c.full S s).mp sS
    obtain ⟨x,sx⟩ := name_value_l (R := R) (z := z) (U := g) (show Name_d M B s₀ from ⟨S,sS₀,support⟩)
    exact ⟨v.map x,(graphRead (c.map s₀) (v.map x)).mpr ⟨s₀,x,sS₀,rfl,rfl,sx⟩⟩
  · intro a
    constructor
    · intro ay
      obtain ⟨x,xy,rfl⟩ := (v.full y₀ a).mp ay
      obtain ⟨s,p,sp,gp,sx⟩ := (qval_mem_l O Z generic ty₀).mp xy
      have sS := (supp_entry_l M support tS sp).1
      exact ⟨c.map s,c.mem.mpr sS,
        (rows (c.map s) (c.map t₀)).mpr ⟨c.mem.mpr sS,c.mem.mpr tS,(accept s t₀).mpr ⟨p,gp,sp⟩⟩,
        (graphRead (c.map s) (v.map x)).mpr ⟨s,x,sS,rfl,rfl,sx⟩⟩
    · rintro ⟨s,sS,st,sa⟩
      obtain ⟨s₀,x,sS₀,rfl,rfl,sx⟩ := (graphRead s a).mp sa
      obtain ⟨p,gp,sp⟩ := (accept s₀ t₀).mp ((rows _ _).mp st).2.2
      exact v.mem.mpr ((qval_mem_l O Z generic ty₀).mpr ⟨s₀,p,sp,gp,sx⟩)

#print axioms gh_native_name_read_from_generic

/-- One first-order formula using the same three symmetric-real
parameters and only original ground parameters (the old numbering,
name and support). It quantifies over the recovered generic rather
than including that new set as a parameter. -/
set_predicate GhFreshGroundValue / ghFreshGroundValue_m (w κ p one a r m Q t S τ y) in M using I, Z, Z.1 :=
  ⟪∃ H, GhGenericMaskRead(w,κ,p,one,a,r,m,Q,t,H) ∧ GhNativeNameRead(Q,H,S,τ,y)⟫

include Z in
theorem gh_fresh_ground_value_unique {w κ p one a r m Q t S τ y z : M.Domain}
    (h : GhFreshGroundValue Z w κ p one a r m Q t S τ y)
    (d : GhFreshGroundValue Z w κ p one a r m Q t S τ z) : y=z := by
  obtain ⟨H,hH,hy⟩ := h
  obtain ⟨H',hH',hz⟩ := d
  cases gh_generic_mask_read_unique Z hH hH'
  exact gh_native_name_read_unique Z hy hz

/-- Every actual set of the small-forcing ground M[g], checked into
the fresh full collapse, is uniquely definable from only original
ground parameters and a single fixed finite tuple of genuine
symmetric reals. No choice of new parameters from M[g] remains.
This is the parameter-elimination step for the defining symmetric
HOD class, not an identification of the old and new pointclasses. -/
theorem gh_fresh_ground_parameters_real_definable
    {w A P R W Q T b κ o one : M.Domain}
    (hw : M.IsOmega w) (ho : M.mem o w) (empty : ∀ x, ¬ M.mem x o)
    (hone : M.mem one w) (suc : M.SuccessorOf one o)
    (ord : M.IsOrdinal κ) (inh : ∃ i, M.mem i κ)
    (heights : M.IsSetFunctionFromTo I A w W) (row : Entry_d M o κ A)
    (size : M.CardinalLessOrEqual I Q κ)
    (O : Cond_order_d M Q T Q) (product : Fp_product_d Z w A P R)
    {g} (hg : Generic_d M Q T Q g) (gb : g b)
    (j : M.Domain → (ext M Z Q T Q g).Domain)
    (ji : Function.Injective j) (jf : ∀ a y, (ext M Z Q T Q g).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q g t (j a))
    {K} (k : Generic_d (ext M Z Q T Q g) (j P) (j R) (j P) K)
    {r'} (name' : Rp_name_d (preserves_zf_l O Z hg) (j w) (j A) (j P) r') :
    let E := ext M Z Q T Q g
    let ZE := preserves_zf_l O Z hg
    let Y := ext E ZE (j P) (j R) (j P) K
    let ZY := preserves_zf_l ((product.ground_image_l Z ZE j ji jf hw
          (image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) hw) heights).order_l ZE) ZE k
    ∃ v : FullMap E Y, (∀ a, Gval_d E (j P) (j R) (j P) K a (v.map a)) ∧
      ∃ p t : M.Domain, ∃ X a r m : Y.Domain, Qval_d E (j P) (j R) (j P) K r' X ∧
        Y.mem a X ∧ Y.mem r X ∧ Y.mem m X ∧
        ∀ x : E.Domain, ∃ S τ : M.Domain,
          GhFreshGroundValue ZY (v.map (j w)) (v.map (j κ)) (v.map (j p)) (v.map (j one))
            a r m (v.map (j Q)) (v.map (j t)) (v.map (j S)) (v.map (j τ)) (v.map x) ∧
          ∀ y, GhFreshGroundValue ZY (v.map (j w)) (v.map (j κ)) (v.map (j p)) (v.map (j one))
            a r m (v.map (j Q)) (v.map (j t)) (v.map (j S)) (v.map (j τ)) y → y=v.map x := by
  dsimp only
  let E := ext M Z Q T Q g
  let ZE := preserves_zf_l O Z hg
  let Y := ext E ZE (j P) (j R) (j P) K
  let ZY := preserves_zf_l ((product.ground_image_l Z ZE j ji jf hw
          (image_omega_kp_l j ji jf Z (ZF.modelsKP ZE) hw) heights).order_l ZE) ZE k
  obtain ⟨H,hH,v,vg,p,t,X,a,r,m,vX,aX,rX,mX,hcode⟩ :=
    gh_small_generic_symmetric_real_code Z hw ho empty hone suc ord inh heights row size O product hg gb
      j ji jf checks k name'
  refine ⟨v,vg,p,t,X,a,r,m,vX,aX,rX,mX,fun x => ?_⟩
  obtain ⟨τ,⟨S,τS,supp⟩,val⟩ := value_name_l x
  have read := gh_native_name_read_from_generic Z O hg gb supp τS j ji jf checks hH ZY v val
  have result : GhFreshGroundValue ZY (v.map (j w)) (v.map (j κ)) (v.map (j p)) (v.map (j one))
      a r m (v.map (j Q)) (v.map (j t)) (v.map (j S)) (v.map (j τ)) (v.map x) :=
    ⟨v.map H,hcode,read⟩
  exact ⟨S,τ,result,fun y hy => gh_fresh_ground_value_unique ZY hy result⟩

#print axioms gh_fresh_ground_value_unique
#print axioms gh_fresh_ground_parameters_real_definable

end UltimateL.Intro.RankMarker
