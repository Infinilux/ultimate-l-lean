import ColumnZhuArithmeticLiteralPC
import UltimateL_WoodinGHConeParameters
import ColumnHCTransport
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate ZhuNpairPins / zhuNpairPins_m (w f g NP) in M using Z.1,J :=
  ⟪Npair_d(w,NP)∧∀i j k,Np_d(NP,i,j,k)↔rd_entry0_sat_l(k,i,f)∧rd_entry0_sat_l(k,j,g)⟫

include Z in
theorem zhu_raw_np_unique {w f g NP NP':M.Domain}
    (p:ZhuNpairPins Z w f g NP)(q:ZhuNpairPins Z w f g NP'):NP=NP':=by
  have sub {P Q:M.Domain}(p:ZhuNpairPins Z w f g P)(q:ZhuNpairPins Z w f g Q):M.MemberSubset P Q:=by
    obtain ⟨⟨D,dp,db⟩,pr⟩:=p
    intro t tp
    obtain ⟨a,k,tk⟩:=db.1.1.1.1 t tp
    have ak:Rd_entry_d a k P:=⟨t,tk,tp⟩
    obtain ⟨i,_,j,_,aij⟩:=(dp a).mp (db.1.1.input_mem_of_pairMember ak)
    have hit:Np_d J P i j k:=⟨a,aij,ak⟩
    obtain ⟨b,bij,bk⟩:=(q.2 i j k).mpr ((pr i j k).mp hit)
    obtain rfl:=J.unique aij bij
    obtain ⟨t',tp',tq⟩:=bk
    exact J.unique tk tp' ▸ tq
  exact Z.1.eq_of_same_members _ _ fun t=>⟨sub p q t,sub q p t⟩

include Z in
theorem zhu_raw_np_od {w f g:M.Domain}(hw:M.IsOmega w)(idx:Kc_index_d J w f g):
    ∃NP,Od_d NP∧Npair_d J w NP∧∀i j k,Np_d J NP i j k↔Rd_entry_d k i f∧Rd_entry_d k j g:=by
  let W:=ZFC.models_zf_l (hod_zfc Z)
  let e:=ghHodIncl Z
  obtain ⟨v,hv⟩:=ZF.exists_omega W
  obtain ⟨f₀,g₀,i₀⟩:=kc_index_exists_l W hv
  have ev:w=e.map v:=hw.eq_l Z.1 (YesMetaZFC.Model.Forcing.Internal.image_omega_kp_l e.map e.inj e.full W K hv)
  have ix:Kc_index_d J w (e.map f₀) (e.map g₀):=ev.symm▸(Kc_index_d.image_l W Z e.map e.inj e.full hv i₀)
  obtain ⟨eqf,eqg⟩:=kc_index_unique Z ix idx
  have fo:Od_d f:=eqf▸hod_od_l f₀.property
  have go:Od_d g:=eqg▸hod_od_l g₀.property
  obtain ⟨NP,np,nr⟩:=zhu_raw_np Z hw idx
  let φ:UnarySchema 3:=⟨closedₛ zhuNpairPins_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ:Env M 3:=⟨fun i=>[w,f,g].get i,fun _=>w⟩
  refine ⟨NP,?_,np,nr⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases (od_ordinal_l Z (hw.isOrdinal K))
    (Fin.cases fo (Fin.cases go (fun i=>i.elim0))))
  intro Q
  have law:φ.denote ρ Q↔ZhuNpairPins Z w f g Q:=by
    simp only [φ,schema_eval,zhuNpairPins_sat_l Z];rfl
  exact law.trans ⟨fun h=>zhu_raw_np_unique Z h ⟨np,nr⟩,fun h=>h.symm▸⟨np,nr⟩⟩

#print axioms zhu_raw_np_od
end UltimateL.RouteCol
