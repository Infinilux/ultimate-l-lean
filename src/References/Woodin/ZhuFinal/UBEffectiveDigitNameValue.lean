import UBEffectiveDigitNameImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000

include Z ZE in
theorem eff_digit_votes {w R F N P Q k:M.Domain}{G G0 r:E.Domain}(e:FullMap M E)
    (rf:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (kf:M.IsSetFunctionFromTo J k Q P)
    (body:∀T q,Rd_entry_d T q k→EffAnalyticBody Z R F N T q)
    (readG:∀p,E.mem (e.map p) G0↔M.mem p P∧∃T q,E.mem (e.map T) G∧Rd_entry_d T q k∧M.MemberSubset q p)
    (gsub:E.MemberSubset G (e.map Q))
    (read:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧
      ∃p,E.mem (e.map p) G0∧∀x,M.mem x p→Rd_entry_d n v x)
    (n v:M.Domain):
    Rd_entry_d (e.map n) (e.map v) r↔∃T,E.mem (e.map T) G∧EffDigitVote Z w R F N T n v:=by
  constructor
  · intro nv
    obtain ⟨nw,p,pg,hit⟩:=(read n v).mp nv
    have vw:M.mem v w:=e.mem.mp (rf.output_mem_of_pairMember nv)
    obtain ⟨_,T,q,Tg,Tq,qp⟩:=(readG p).mp pg
    exact ⟨T,Tg,nw,vw,fun y yr hy=>hit y (qp y ((body T q Tq y).mpr ⟨yr,hy⟩))⟩
  · rintro ⟨T,Tg,nw,vw,vote⟩
    have tq:M.mem T Q:=e.mem.mp (gsub (e.map T) Tg)
    obtain ⟨q,qP,Tq⟩:=kf.2.2 T tq
    have qg:E.mem (e.map q) G0:=(readG q).mpr ⟨qP,T,q,Tg,Tq,fun _ h=>h⟩
    exact (read n v).mpr ⟨nw,q,qg,fun y yq=>by
      obtain ⟨yr,hit⟩:=(body T q Tq y).mp yq
      exact vote y yr hit⟩

include Z ZE in
/-- Exact actual native named value of the shared analytic generic. -/
theorem eff_digit_name_value {w R F N Q V b τ:M.Domain}{G r:E.Domain}
    (e:FullMap M E)
    (order:Cond_order_d M Q V Q)(gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G))
    (bp:M.mem b Q)
    (name:EffDigitName Z w R F N Q b τ)
    (rf:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (votes:∀n v,Rd_entry_d (e.map n) (e.map v) r↔∃T,E.mem (e.map T) G∧EffDigitVote Z w R F N T n v)
    (s:FullMap (extension_l M Z Q V Q (fun q=>E.mem (e.map q) G)) E)
    (ground:∀a σ v,Check_d M b a σ→Qval_d M Q V Q (fun q=>E.mem (e.map q) G) σ v→s.map v=e.map a):
    ∃u,Qval_d M Q V Q (fun q=>E.mem (e.map q) G) τ u∧s.map u=r:=by
  let Gp:=fun q=>E.mem (e.map q) G
  let X:=extension_l M Z Q V Q Gp
  obtain ⟨u,uv⟩:=name_value_l (R:=V) (z:=Q) (U:=Gp) name.name
  refine ⟨u,uv,ZE.1.eq_of_same_members _ _ fun p=>?_⟩
  constructor
  · intro pu
    obtain ⟨p0,p0u,rfl⟩:=(s.full u p).mp pu
    obtain ⟨σ,T,st,Tg,sv⟩:=(qval_mem_l order Z gen uv).mp p0u
    obtain ⟨_,n,v,k,kp,ck,nw,vw,vote⟩:=(name.rows σ T).mp st
    have pk:s.map p0=e.map k:=ground k σ p0 ck sv
    obtain ⟨p,pair,pr⟩:=(votes n v).mpr ⟨T,Tg,nw,vw,vote⟩
    exact pk.symm ▸ (kpair_unique_l E ZE.1 pair (image_kpair_l e.map e.full kp)) ▸ pr
  · intro pr
    obtain ⟨n,nw,v,vw,kp⟩:=(fn0_of_function_l KE rf).1 p pr
    obtain ⟨n0,n0w,rfl⟩:=(e.full w n).mp nw
    obtain ⟨v0,v0w,rfl⟩:=(e.full w v).mp vw
    obtain ⟨k,kp0⟩:=J.total n0 v0
    have pk:=kpair_unique_l E ZE.1 (image_kpair_l e.map e.full kp0) kp
    have nv:Rd_entry_d (e.map n0) (e.map v0) r:=⟨p,kp,pr⟩
    obtain ⟨T,Tg,vote⟩:=(votes n0 v0).mp nv
    obtain ⟨σ,ck,ns,_⟩:=zf_check_l M Z bp k
    obtain ⟨v0',sv⟩:=name_value_l (R:=V) (z:=Q) (U:=Gp) ns
    have mem:X.mem v0' u:=(qval_mem_l order Z gen uv).mpr
      ⟨σ,T,(name.rows σ T).mpr ⟨(gen.proper T Tg).1,n0,v0,k,kp0,ck,vote⟩,Tg,sv⟩
    exact ((ground k σ v0' ck sv).trans pk) ▸ s.mem.mpr mem

#print axioms eff_digit_name_value
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
