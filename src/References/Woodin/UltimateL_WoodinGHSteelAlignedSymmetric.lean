import UltimateL_WoodinSteelPrescribedCollapseHeight
import UltimateL_WoodinDerivedHCTowerReals
import YesMetaZFC.SetTheory.Stationary.CountableSharpCommon

/-! # An actual cofinal tower and a matched symmetric product collapse

The common-collapse forcing is constructed from the actual bounded
tower generics. Its generic is constructed over the countable ambient
tower extension. The resulting product generic is not supplied as a
hypothesis. The symmetric real set is the literal value of the canonical
finite-prefix name, and equals the real set of the actual collapsed
native rank cut. This proves the one-matched-collapse part of Steel
DMT 6.6, not the transfer to a previously specified collapse generic. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
local_alias "N" => cr_structure_l C h
local_alias "E" => extension_l M Z P U P G

set_option genCtorIdx false in
set_option genSizeOf false in
set_option genInjectivity false in
structure GhSteelMatchedSymmetricCollapse where
  carrier : M.Domain
  order : M.Domain
  σ : M.Domain
  product : Fp_product_d Z w η carrier order
  name : Rp_name_d Z w η carrier σ
  collapse : M.Domain → Prop
  gen : Generic_d M carrier order carrier collapse
  outer : Structure.{u}
  zouter : outer.Models ZF
  e : FullMap M E
  j : FullMap E outer
  k : FullMap M (extension_l M Z carrier order carrier collapse)
  l : FullMap (extension_l M Z carrier order carrier collapse) outer
  checked : ∀ x, Gval_d M P U P G x (e.map x)
  ordinaryChecked : ∀ x, Gval_d M carrier order carrier collapse x (k.map x)
  sameChecks : ∀ x, Acc M.mem x → l.map (k.map x) = j.map (e.map x)
  rawCut : N.Domain
  rawCutImage : Cr_image_d C h W rawCut
  nonemptyCut : Nonempty {x // N.mem x rawCut}
  native : (rt_model_l rawCut nonemptyCut).Models ZFC
  lift : FullMap (rt_model_l rawCut nonemptyCut) E
  towerCut : E.Domain
  chartOnto : ∀ x, E.mem x towerCut ↔ ∃ y, lift.map y = x
  ordinals : ∀ x, E.mem x towerCut ∧ E.IsOrdinal x ↔ E.mem x (e.map m)
  rawOmega : (rt_model_l rawCut nonemptyCut).Domain
  rawReals : (rt_model_l rawCut nonemptyCut).Domain
  cutOmega : lift.map rawOmega = e.map w
  rawOmegaImage : Cr_image_d C h w rawOmega.val
  cutBaire : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l native))) rawOmega rawReals
  collapseReals : (extension_l M Z carrier order carrier collapse).Domain
  value : Qval_d M carrier order carrier collapse σ collapseReals
  sameRealSet : l.map collapseReals = j.map (lift.map rawReals)

private theorem gh_steel_real_rows_equal {H F : Structure.{u}} (z : F.Models ZF)
    (k : FullMap M H) (l : FullMap H F) (i : M.Domain → F.Domain) {w : M.Domain}
    (fix : ∀ n, M.mem n w → l.map (k.map n) = i n)
    {y : H.Domain} {x : F.Domain} (fy : Fn0_d (k.map w) (k.map w) y)
    (fx : Fn0_d (i w) (i w) x) (read : Fn_read_d i k.map y x) : l.map y = x := by
  have typed p (hp : H.mem p y) : ∃ a b, KPair_d H p a b := by
    obtain ⟨a,_,b,_,h⟩ := fy.1 p hp
    exact ⟨a,b,h⟩
  have rows : Fn_read_d i k.map y (l.map y) := by
    intro a b
    refine (image_entries_l l.map l.full typed a b).trans ⟨?_,?_⟩
    · rintro ⟨u,v,uv,rfl,rfl⟩
      obtain ⟨m,hm,rfl⟩ := (k.full w u).mp (fy.bound_l uv).1
      obtain ⟨n,hn,rfl⟩ := (k.full w v).mp (fy.bound_l uv).2
      exact ⟨m,n,(fix m hm).symm,(fix n hn).symm,uv⟩
    · rintro ⟨m,n,rfl,rfl,mn⟩
      exact ⟨k.map m,k.map n,mn,fix m (k.mem.mp (fy.bound_l mn).1),fix n (k.mem.mp (fy.bound_l mn).2)⟩
  have rel : F.IsSetRelation (kp_pair_l (ZF.modelsKP z)) (l.map y) := by
    intro p hp
    obtain ⟨p₀,h,rfl⟩ := (l.full y p).mp hp
    obtain ⟨a,b,hp₀⟩ := typed p₀ h
    exact ⟨l.map a,l.map b,image_kpair_l l.map l.full hp₀⟩
  exact rows.unique_l (ZF.modelsKP z) read rel (fn0_function_l (ZF.modelsKP z) fx).1.1

set_option maxHeartbeats 8000000 in
/-- Starting with the actual countable tower, construct one matching
product collapse, a common full ambient copy of both real sets, and a
rank cut reaching every ground ordinal below the measurable budget.
Only the ground natural numbers are assumed externally well-founded. -/
theorem gh_steel_match_symmetric_collapse
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (std : Acc M.mem w)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (meas : Measurable_d I m) :
    Nonempty (GhSteelMatchedSymmetricCollapse C h) := by
  let O := ft_order_l Z h.carrier h.order
  let ZE := preserves_zf_l O Z h.generic
  let ZN := ZFC.models_zf_l (cr_models_zfc_l C h)
  have regular := meas.regular_l I Z
  have strong := meas.strong_limit_l I C
  have above : M.mem w m := by
    obtain ⟨_,w',_,hw',hm,_⟩ := meas
    exact hw'.eq_l Z.1 h.omega ▸ hm
  obtain_dep ⟨e,ei,ef,eg,U₀,trU,keepU,heightU,nu,zU,trace,src,bound,A,q,B,T,f,quot,iso⟩ :=
    fe_extension_bounded_l C h.omega h.rank h.carrier h.order h.generic meas
  obtain ⟨w₀,iw⟩ := cr_image_total_l C h w
  obtain ⟨m₀,im⟩ := cr_image_total_l C h m
  obtain ⟨W₀,iW⟩ := cr_image_total_l C h W
  obtain_dep ⟨rank,tr,nb,zB⟩ := cr_rank_model_l C h iw im iW above regular strong
  obtain_dep ⟨_,_,f₀,D,f₁,lo,map,rel,nd,zD⟩ := cr_rank_collapse_l C h ZE e ei ef
    above regular strong quot iso iw im iW
  obtain_dep ⟨u,ww,r,iw₀,space,ωRead,rRead,reals,all⟩ :=
    cr_rank_reals_l C h ZE e ei ef above regular strong iW lo.transitive rel nd zD
  obtain ⟨t,chart⟩ := actual_tower_rank_full_chart C h rel lo.transitive nb
  let wn : (rt_model_l W₀ nb).Domain := ⟨ww,(rel.left ww).mpr ⟨e w,ωRead⟩⟩
  let rn : (rt_model_l W₀ nb).Domain := ⟨r,(rel.left r).mpr ⟨u,rRead⟩⟩
  have wEq : t.map wn = e w := (rel.compare _ _ _ _ (chart wn) ωRead).1.mp rfl
  have rEq : t.map rn = u := (rel.compare _ _ _ _ (chart rn) rRead).1.mp rfl
  have baire : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zB))) wn rn := by
    let z := ZFC.models_zf_l zB
    refine ⟨rt_omega_l tr nb ZN.1 wn space.1,fun x => ?_⟩
    exact (space.2 x.val).trans ⟨fun ff => fn0_function_l (ZF.modelsKP z)
      ((rt_fn_l tr nb ZN.1 wn wn x).mpr (fn0_of_function_l (ZF.modelsKP ZN) ff)),
      fun ff => fn0_function_l (ZF.modelsKP ZN)
      ((rt_fn_l tr nb ZN.1 wn wn x).mp (fn0_of_function_l (ZF.modelsKP z) ff))⟩
  have chartOnto x : E.mem x D ↔ ∃ y, t.map y = x := by
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (rel.right _).mp hx
      let y₀ : (rt_model_l W₀ nb).Domain := ⟨y,(rel.left _).mpr ⟨x,hy⟩⟩
      exact ⟨y₀,(rel.compare _ _ _ _ (chart y₀) hy).1.mp rfl⟩
    · rintro ⟨y,rfl⟩
      exact (rel.right _).mpr ⟨y.val,chart y⟩
  obtain ⟨Ht,hits,_⟩ := h.generic.value_set_l Z O e eg
  have wW := ZF.v_ordinal_mem_l I Z h.rank above
  obtain ⟨B₀,T₀,S,V₀,product,_,_,poset,p,hp,top⟩ :=
    cr_common_forcing_l C h e ei ef eg regular.isLimitOrdinal wW
  obtain ⟨σ,name⟩ := rp_name_exists_l Z h.omega h.heights product
  obtain ⟨enumE,ontoE⟩ := extension_countable_l Z (B := P) (R := U) (z := P) (G := G) enum onto
  obtain ⟨g,gen,_⟩ := internal_generic_l poset.order enumE ontoE hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP ZE) S (eq ▸ hp))
  let F := extension_l E ZE S V₀ S g
  let ZF₀ := preserves_zf_l poset.order ZE gen
  obtain_dep ⟨j,ji,jf,jg,H,sub,gH,union,A_H,av,k,ki,kf,kg,left,right⟩ :=
    cr_common_real_union_l C h ZE e ei ef hits regular.isLimitOrdinal inc
      quot iW rank nb zB lo.transitive rel nd zD reals product name poset gen
  let tG : M.Domain → Prop := fun p => F.mem (j (e p)) H
  let RH := extension_l M Z B₀ T₀ B₀ tG
  let jE : FullMap E F := ⟨j,ji,jf⟩
  let eM : FullMap M E := ⟨e,ei,ef⟩
  let i := eM.composed jE
  have Hread x : F.mem x H ↔ ∃ p, tG p ∧ i.map p = x := by
    constructor
    · intro hx
      obtain ⟨p,_,hp⟩ := (i.full B₀ x).mp (sub x hx)
      exact ⟨p,(show F.mem (i.map p) H from hp.symm ▸ hx),hp⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain_dep ⟨l,li,lf,commute⟩ := cs_generic_image_l Z ZF₀ (product.order_l Z) gH
    i.map i.inj i.full Hread
  let ell : FullMap RH F := ⟨l,li,lf⟩
  let kM : FullMap M RH := ⟨k,ki,kf⟩
  have agree : l A_H = j u := ZF₀.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (lf A_H x).mp hx
      obtain_dep ⟨fy,v,hv,read⟩ := right y hy
      have eq := gh_steel_real_rows_equal ZF₀ kM ell i.map
        (fun n hn => commute k kg n (std.inv hn))
        fy ((left v).mp hv).1 read
      change F.mem (ell.map y) (j u)
      rw [eq]
      exact hv
    · intro hx
      obtain_dep ⟨fx,y,hy,read⟩ := (left x).mp hx
      have eq := gh_steel_real_rows_equal ZF₀ kM ell i.map
        (fun n hn => commute k kg n (std.inv hn))
        ((right y hy).1) fx read
      exact (lf A_H x).mpr ⟨y,hy,eq⟩
  exact ⟨⟨B₀,T₀,σ,product,name,tG,gH,F,ZF₀,eM,jE,kM,ell,eg,kg,commute k kg,
    W₀,iW,nb,zB,t,D,chartOnto,cr_rank_height_l C h ZE e ei ef meas quot iso lo map iW rel,
    wn,rn,wEq,iw₀,baire,A_H,av,rEq.symm ▸ agree⟩⟩

set_option maxHeartbeats 1600000 in
/-- The comparison reaches the specified old ordinal, not merely an
ordinal of identical theory. Its two images are literally equal in the
common outer model. -/
theorem GhSteelMatchedSymmetricCollapse.old_ordinal
    (a : GhSteelMatchedSymmetricCollapse C h) {β : M.Domain}
    (hβ : M.mem β m) (wfβ : Acc M.mem β) :
    ∃ p : (rt_model_l a.rawCut a.nonemptyCut).Domain,
      (rt_model_l a.rawCut a.nonemptyCut).IsOrdinal p ∧
      a.lift.map p = a.e.map β ∧ a.j.map (a.lift.map p) = a.l.map (a.k.map β) := by
  have tower := (a.ordinals (a.e.map β)).mpr (a.e.mem.mpr hβ)
  obtain ⟨p,ep⟩ := (a.chartOnto _).mp tower.1
  have ZE := preserves_zf_l (ft_order_l Z h.carrier h.order) Z h.generic
  have ZB := ZFC.models_zf_l a.native
  have ord := (image_ordinal_kp_iff_l a.lift.map a.lift.inj a.lift.full
    (ZF.modelsKP ZB) (ZF.modelsKP ZE)).mpr (ep.symm ▸ tower.2)
  exact ⟨p,ord,ep,(congrArg a.j.map ep).trans (a.sameChecks β wfβ).symm⟩

set_option maxHeartbeats 4500000 in
/-- Construct actual generics on both sides and reach a prescribed
accessible old ordinal. No externally specified ordinary generic or
unproved matching theorem is used. -/
theorem gh_steel_build_matched_symmetric_at (c : Sealing.Context.{u})
    {η A β : c.M.Domain}
    (seq : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c.C))) c.w η)
    (std : Acc c.M.mem c.w) (wfβ : Acc c.M.mem β) (ord : c.M.IsOrdinal β)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c.C))) c.w A) :
    ∃ m W P U b V K L α G, ∃ h : Cr_context_d c.C c.w m W P U b V K η L α G,
      ∃ pack : GhSteelMatchedSymmetricCollapse c.C h,
        ∃ p : (rt_model_l pack.rawCut pack.nonemptyCut).Domain,
          (rt_model_l pack.rawCut pack.nonemptyCut).IsOrdinal p ∧
          pack.lift.map p = pack.e.map β ∧
          pack.j.map (pack.lift.map p) = pack.l.map (pack.k.map β) := by
  let Zc := ZFC.models_zf_l c.C
  let I₀ := kp_pair_l (ZF.modelsKP Zc)
  obtain ⟨m,meas,bm,under⟩ := steel_native_measurable_budget c seq ord
  obtain ⟨W,rank⟩ := ZF.v_exists_l I₀ Zc meas.1.1
  obtain ⟨enum,onto⟩ := c.count
  obtain_dep ⟨P,U,b,V,K,L,α,G,h,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    steel_build_native_height_chart c.C enum onto c.omega seq under meas rank reals
  have inc i j d e (hs : c.M.SuccessorOf j i) (pi : Rd_entry_d i d η) (pj : Rd_entry_d j e η) :=
    seq.increasing i j d e hs.predecessor_mem pi pj
  obtain ⟨pack⟩ := gh_steel_match_symmetric_collapse c.C h enum onto std inc meas
  obtain ⟨p,op,read,same⟩ := pack.old_ordinal c.C h bm wfβ
  exact ⟨m,W,P,U,b,V,K,L,α,G,h,pack,p,op,read,same⟩

#print axioms gh_steel_build_matched_symmetric_at
#print axioms gh_steel_match_symmetric_collapse
end UltimateL.Intro.RankMarker
