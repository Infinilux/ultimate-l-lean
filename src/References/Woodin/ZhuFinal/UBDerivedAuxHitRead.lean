import UBDerivedAuxUnionValue
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 3000000

include Z ZE in
theorem vp_aux_hits_all (e : FullMap M E) {w R : M.Domain} {T Q U : E.Domain} {G : E.Domain→Prop}
    {ω A A₀ P L F B : (hb_model_l ZE T).Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (real' : Baire_d IE (e.map w) (e.map R))
    (capture : ∀ b,M.mem b R→VpCommonHODReal Z ZE e T w b)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (table : (hb_model_l ZE T).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) F ω B)
    (rows : ∀ n t,Entry_d (hb_model_l ZE T) n t F→VpPrefixRow (hb_model_zf_l ZE T) ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState ω.val F.val p)
    (order : ∀ q p,Entry_d E q p U↔E.mem q Q∧E.mem p Q∧VpAuxLower ZE q p)
    (gen : Generic_d E Q U Q G) :
    let W := hb_model_l ZE T
    let _ZW := hb_model_zf_l ZE T
    (∀ D,Dense_set_d W P L P D→∃ (z : E.Domain) (n : W.Domain) (H : E.Domain) (a : W.Domain),G z∧KPair_d E z n.val H∧E.mem a.val H∧W.mem a D)∧
    (∀ x,M.mem x R→∃ z,G z∧VpAuxHasReal ω.val F.val T z (e.map x)) := by
  intro W ZW
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨p,pg⟩ := gen.inhabited
  refine ⟨?_,?_⟩
  · intro D dense
    obtain ⟨D₀,d,rd⟩ := vp_aux_dense_full Z ZE e real dc real' supply table rows qs order dense
    obtain ⟨z,gz,zd⟩ := gen.meets p pg D₀ (fun q hq=>d.2 q hq.1 hq.2.1)
    obtain ⟨_,n,H,a,zt,ah,aD⟩ := (rd z).mp zd
    obtain ⟨n',H',C,S,hn,zp,stage,hs,g⟩ := (vp_aux_state_read ZW ZE j supply.prod table rows).mp ((qs z).mp (gen.proper z gz).1)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E zt zp
    obtain ⟨a',aD',rfl⟩ := (j.full D a).mp aD
    exact ⟨z,n',H,a',gz,zp,ah,aD'⟩
  · intro x xr
    obtain ⟨D₀,d,rd⟩ := vp_aux_dense_real Z ZE e real dc real' capture supply table rows qs order xr
    obtain ⟨z,gz,zd⟩ := gen.meets p pg D₀ (fun q hq=>d.2 q hq.1 hq.2.1)
    exact ⟨z,gz,((rd z).mp zd).2⟩

variable {W : Structure.{0}} (ZW : W.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
include ZW ZE in
/-- A real demand is read back into actual fixed old HOD support
and a literal accepted finite prefix. This reading can be carried
into any subsequent full-map extension without preserving HOD. -/
theorem vp_aux_named_state_read (j : FullMap W E) {ω A P L F B : W.Domain} {T z x : E.Domain}
    (hod : ∀ V:E.Domain,Hb_d T V→∃ a:W.Domain,j.map a=V)
    (prod : Fp_product_d ZW ω A P L) (table : W.IsSetFunctionFromTo J F ω B)
    (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t)
    (state : VpAuxState (j.map ω) (j.map F) z)
    (has : VpAuxHasReal (j.map ω) (j.map F) T z x) :
    ∃ n H C S V τ,W.mem n ω∧KPair_d E z (j.map n) H∧Fp_prefix_d ZW ω A n C S∧
      E.MemberSubset H (j.map C)∧Generic_d W C S C (fun q=>E.mem (j.map q) H)∧
      W.mem τ V∧Supp_d W C V∧Nv_value_d (M:=E) H (j.map V) (j.map τ) x := by
  obtain ⟨n,nw,H,t,C,S,D,b,V,τ,pair,nt,tc,bsd,Vh,supp,val⟩ := has
  obtain ⟨n₀,t₀,nt₀,en,et⟩ := image_entry_pull_l KW ZE.1 j.map j.inj j.full nt
  subst n t
  obtain ⟨C₀,S₀,D₀,b₀,tc₀,bsd₀,stage,family⟩ := rows n₀ t₀ nt₀
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E tc (image_kpair_l j.map j.full tc₀)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E bsd (image_kpair_l j.map j.full bsd₀)
  obtain ⟨n',H',C',S',hn',pair',stage',hs,gen⟩ := (vp_aux_state_read ZW ZE j prod table rows).mp state
  obtain ⟨en',rfl⟩ := kpair_injective_l E pair pair'
  obtain rfl := j.inj en'
  have ce : C'=C₀ := ZW.1.eq_of_same_members _ _ fun a=>(stage'.conditions a).trans (stage.conditions a).symm
  subst C'
  have rel p q : Entry_d W p q S'↔Entry_d W p q S₀ := (stage'.order p q).trans (stage.order p q).symm
  have gen' := vp_generic_order_congr gen (fun p q _ _=>rel p q)
  obtain ⟨V₀,rfl⟩ := hod V Vh
  obtain ⟨τ₀,τV,rfl⟩ := (j.full V₀ τ).mp val.1
  exact ⟨n₀,H,C₀,S₀,V₀,τ₀,j.mem.mp nw,pair,stage,hs,gen',τV,(image_supp_l KW ZE.1 j.map j.inj j.full).mpr supp,val⟩

#print axioms vp_aux_hits_all
#print axioms vp_aux_named_state_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
