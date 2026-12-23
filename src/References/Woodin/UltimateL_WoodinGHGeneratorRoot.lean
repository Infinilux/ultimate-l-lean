import UltimateL_WoodinGHGeneratorHull

/-! For naming an original root it is necessary and sufficient to name
a real-set generator of *some* ready level where the original definition
works. No ambient height bound or name for the original graph, level, or
surjection is needed. The replacement can use a different ordinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem localReady {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    {T S : N.Domain} (tr : N.TransitiveSet T) (st : N.mem S T)
    (r : GhReadyAt (M:=M) (e.map S) (e.map T) (e.mem.mpr st)) : GhReadyAt (M:=N) S T st := by
  let η : Env (rt_model_l T ⟨⟨S,st⟩⟩) 1 := ⟨fun _ => ⟨S,st⟩,fun _ => ⟨S,st⟩⟩
  let η' : Env (rt_model_l (e.map T) ⟨⟨e.map S,e.mem.mpr st⟩⟩) 1 :=
    ⟨fun _ => ⟨e.map S,e.mem.mpr st⟩,fun _ => ⟨e.map S,e.mem.mpr st⟩⟩
  have h := (ghReady_sat_l (rt_model_ext_l Z.1 (image_transitive_l e.map e.full tr) _) η' .newest).mpr r
  exact (ghReady_sat_l (rt_model_ext_l W.1 tr _) η .newest).mp
    ((gh_unary_on_image e tr st (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)).mpr h)

set_option maxHeartbeats 2400000 in
theorem gh_named_root_iff_named_generator {w R θ B S x : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (outer : Seed (M:=M) B R S)
    (xr : M.mem x R) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    GhNamedOriginalRoot Z R θ S x φ ↔
    ∃ A U T, La_d S A ∧ M.MemberSubset A R ∧ Seed (M:=M) A R U ∧ M.TransitiveSet T ∧
      (∃ st : M.mem U T, GhReadyAt (M:=M) U T st) ∧ GhNativeRootDecoder (M:=M) T x φ := by
  constructor
  · rintro ⟨A,U,_,T,_,named,_,_,_,ar,seed,_,_,tr,_,_,ready,root⟩
    exact ⟨A,U,T,named,ar,seed,tr,ready,root⟩
  rintro ⟨A,U,T,named,ar,seed,tr,⟨st,ready⟩,root⟩
  obtain ⟨_,_,layer,_,_⟩ := gh_ready_limit Z tr st ready
  let L := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let k := ZF.modelsKP W
  let j := la_inner_l Z seed.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := seed.real Z
  let a : L.Domain := ⟨A,seed.contains_left Z⟩
  let u : L.Domain := ⟨U,la_seed_l U (ZF.models_kpi_l Z)⟩
  let t : L.Domain := ⟨T,la_layer_l U (ZF.models_kpi_l Z) layer⟩
  obtain ⟨x',xr',rfl⟩ := (e.full r x).mp xr
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r:=r) real
  obtain ⟨u',us⟩ := seed_exists W a r
  have eq : u'=u := Subtype.ext ((us.image Z W j).unique Z seed)
  have tn : L.TransitiveSet t := fun b h c cb => tr b.val h c.val cb
  have ri := localReady Z W e tn (show L.mem u t from st) ready
  have di := (gh_exact_native_root_full_image e tn cl).mpr
    (show GhNativeRootDecoder (M:=M) (e.map t) (e.map x') φ from root)
  obtain ⟨V,G,tv,gf,go,⟨sv,rd⟩,point⟩ := gh_hull_on_ready_generator W hv
    (show L.MemberSubset a r from fun b h => ar b.val h) (show Seed (M:=L) a r u from eq ▸ us)
    xr' tn st ri cl di
  have tr' := image_transitive_l e.map e.full tv
  have fn' : M.IsSetFunctionFromTo J G.val R V.val :=
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gf
  have onto' : M.IsSetSurjectiveOnto J G.val R V.val := by
    intro b bv
    obtain ⟨q,qv,rfl⟩ := (e.full V b).mp bv
    obtain ⟨c,cr,cq⟩ := go q qv
    exact ⟨e.map c,e.mem.mpr cr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 c q G).mp cq⟩
  have re := gh_ready_at_full_image Z W e tv sv rd
  obtain ⟨β,_,lv,_,_⟩ := gh_ready_limit Z tr' (e.mem.mpr sv) re
  have below := partial_level_below_theta Z th seed.transitive lv
    (partialRealCode_of_surjection Z (fun _ => id) fn' onto')
  have lift {y : M.Domain} (h : La_d U y) : La_d S y := gh_real_seed_monotone_param Z outer named seed h
  exact ⟨A,U,β,V.val,G.val,named,lift u.property,lift V.property,lift G.property,
    ar,seed,below,lv,tr',fn',onto',⟨e.mem.mpr sv,re⟩,(gh_exact_native_root_full_image e tv cl).mp point⟩

#print axioms gh_named_root_iff_named_generator
end UltimateL.Intro.RankMarker
