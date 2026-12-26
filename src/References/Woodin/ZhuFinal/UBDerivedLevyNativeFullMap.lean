import UBDerivedLevyNativeComplete
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_native_complete_extends {ω B L p q t a D lam:W.Domain}
    (flat:VpFlatLevy CW ω lam B L)
    (qB:W.mem q B) (tB:W.mem t B)
    (completion:∀ ξ,W.mem ξ D→∃ s,Entry_d W ξ s q∧VpNativeRow J ω p ξ s)
    (support:∀ ξ s,Entry_d W ξ s t→W.mem ξ D)
    (native:VpNativeRead t a) (ap:W.MemberSubset a p) :
    Entry_d W q t L := by
  refine (flat.order q t).mpr ⟨qB,tB,fun ξ s ξs=>?_⟩
  obtain ⟨r,ξr,h⟩ := completion ξ (support ξ s ξs)
  refine ⟨r,ξr,fun b bs=>?_⟩
  obtain ⟨ξl,m,mw,sf⟩ := ((flat.members t).mp tB).2.2 ξ s ξs
  obtain ⟨n,y,pair⟩ := sf.1.1 b bs
  obtain ⟨u,pu⟩ := J.total ξ n
  obtain ⟨c,pc,ca⟩ := (vp_native_read_entry CW native).mpr ⟨ξ,n,s,pu,ξs,⟨b,pair,bs⟩⟩
  obtain ⟨d,pd,dr⟩ := h.2 n y ⟨u,pu,c,pc,ap c ca⟩
  exact (kpair_unique_l W Z.1 pair pd).symm ▸ dr

include CW in
theorem vp_native_read_mono {ω lam B L p q x y:W.Domain}
    (flat:VpFlatLevy CW ω lam B L) (pq:Entry_d W p q L)
    (xp:VpNativeRead p x) (yq:VpNativeRead q y) : W.MemberSubset y x := by
  intro a ay
  obtain ⟨ξ,n,s,u,v,pa,pu,ξs,nv⟩ := (yq a).mp ay
  obtain ⟨t,ξt,st⟩ := ((flat.order p q).mp pq).2.2 ξ s ξs
  obtain ⟨b,pb,bs⟩ := nv
  exact (xp a).mpr ⟨ξ,n,t,u,v,pa,pu,ξt,b,pb,st b bs⟩

include CW in
theorem vp_native_read_compat {ω lam B L X P R p q x y:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (flat:VpFlatLevy CW ω lam B L) (native:Levy Z ω lam X P R)
    (pB:W.mem p B) (qB:W.mem q B) (xp:VpNativeRead p x) (yq:VpNativeRead q y)
    (cmp:Cmp_d W P R P x y) : Cmp_d W B L B p q := by
  obtain ⟨r,rx,ry⟩ := cmp
  obtain ⟨D,df,dl,ds⟩ := vp_flat_support CW hw ((flat.members p).mp pB)
  obtain ⟨E,ef,el,es⟩ := vp_flat_support CW hw ((flat.members q).mp qB)
  obtainₛ F,fr := ⟪D ∪ E⟫
  have ff := ZF.finite_union_l J Z hw df ef fr
  have fl : W.MemberSubset F lam := fun a aF=>((fr a).mp aF).elim (dl a) (el a)
  obtain ⟨t,tB,comp,typed⟩ := vp_native_complete CW hw ol native rx.1 flat ff fl
  have tp := vp_native_complete_extends CW flat tB pB comp
    (fun ξ s ξs=>(fr ξ).mpr (.inl (ds ξ s ξs))) xp ((native.order r x).mp rx.2.2).2.2
  have tq := vp_native_complete_extends CW flat tB qB comp
    (fun ξ s ξs=>(fr ξ).mpr (.inr (es ξ s ξs))) yq ((native.order r y).mp ry).2.2
  exact ⟨t,⟨tB,fun e=>KP.mem_irrefl_d K B (e ▸ tB),tp⟩,tq⟩

include CW in
theorem vp_native_read_dense {ω lam B L X P R p:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (flat:VpFlatLevy CW ω lam B L) (native:Levy Z ω lam X P R) (pP:W.mem p P) :
    ∃ q,W.mem q B∧∀ x,W.mem x P→VpNativeRead q x→Entry_d W x p R := by
  obtain ⟨D,df,dl,ds⟩ := vp_native_support CW hw native pP
  obtain ⟨q,qB,comp,typed⟩ := vp_native_complete CW hw ol native pP flat df dl
  refine ⟨q,qB,fun x xP h=>(native.order x p).mpr ⟨xP,pP,fun a ap=>?_⟩⟩
  obtain ⟨u,y,pa⟩ := ((native.conditions p).mp pP).1.1.1.1 a ap
  obtain ⟨ξ,ξl,n,nw,pu,yξ⟩ := ((native.conditions p).mp pP).2 u y ⟨a,pa,ap⟩
  have ny : VpNativeAt p ξ n y := ⟨u,pu,a,pa,ap⟩
  obtain ⟨s,ξs,row⟩ := comp ξ (ds ξ n y ny)
  exact (h a).mpr ⟨ξ,n,s,u,y,pa,pu,ξs,row.2 n y ny⟩

include CW in
theorem vp_native_full_map {ω lam B L X P R:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (flat:VpFlatLevy CW ω lam B L) (native:Levy Z ω lam X P R) :
    ∃ G,Dmap_d B L B P R P G∧
      ∀ q p,Entry_d W q p G↔W.mem q B∧W.mem p P∧VpNativeRead q p := by
  let ρ : Env W 1 := ⟨fun _=>P,fun _=>P⟩
  let φ : BinarySchema 1 := {code:=closedₛ .conj (.mem .newest (.bound 2)) (vp_native_read_m (.bound 1) .newest)}
  have sat q p : φ.denote ρ q p↔W.mem p P∧VpNativeRead q p := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_native_read_sat_l Z.1]; rfl
  obtain ⟨G,gf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source:=B) (target:=P)
    (fun q qB=>by
      obtain ⟨p,pP,h⟩ := vp_native_read_total CW hw ol native ((flat.members q).mp qB)
      exact ⟨p,(sat q p).mpr ⟨pP,h⟩⟩)
    (fun q _ p r hp hr=>Z.1.eq_of_same_members p r fun a=>(((sat q p).mp hp).2 a).trans (((sat q r).mp hr).2 a).symm)
    (fun q p _ h=>((sat q p).mp h).1)
  have spec q p := (read q p).trans (and_congr_right fun _=>sat q p)
  refine ⟨G,⟨fun q qB _=>(gf.2.2 q qB).imp fun _ h=>h.2,?_,gf.1.2,?_,?_,?_⟩,spec⟩
  · intro q p qp
    obtain ⟨qB,pP,h⟩ := (spec q p).mp qp
    exact ⟨⟨qB,fun e=>KP.mem_irrefl_d K B (e ▸ qB)⟩,pP,fun e=>KP.mem_irrefl_d K P (e ▸ pP)⟩
  · intro p q x y px qy pq
    obtain ⟨pB,xP,h⟩ := (spec p x).mp px
    obtain ⟨qB,yP,k⟩ := (spec q y).mp qy
    exact (native.order x y).mpr ⟨xP,yP,vp_native_read_mono CW flat pq h k⟩
  · intro p q x y px qy cmp
    obtain ⟨pB,xP,h⟩ := (spec p x).mp px
    obtain ⟨qB,yP,k⟩ := (spec q y).mp qy
    exact vp_native_read_compat CW hw ol flat native pB qB h k cmp
  · intro p pP _
    obtain ⟨q,qB,below⟩ := vp_native_read_dense CW hw ol flat native pP
    obtain ⟨x,xP,qx⟩ := gf.2.2 q qB
    exact ⟨q,x,qx,below x xP ((spec q x).mp qx).2.2⟩

#print axioms vp_native_full_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
