import UBDerivedSignedRecode
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem vp_actual_avg_sign_family {w F P₁ D G z o A I Λ Y W HT HS B:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(ord:M.IsOrdinal Λ)(inh:∃a,M.mem a Λ)
    (yp:M.IsCartesianProduct J Y w Λ)(ws:Fseq_space_d J w Y W)
    (pow:M.IsPowerSetOf P₁ F)(gf:M.IsSetFunctionFromTo J G w D)
    (good:∀n V,Rd_entry_d n V G→VpIterGood (M:=M) w F P₁ V)
    (ne:z≠o)(pair:Pair_d M A z o)(ip:M.IsCartesianProduct J I A F)
    (tf:M.IsSetFunctionFromTo J HT F B)(sf:M.IsSetFunctionFromTo J HS F B)
    (tt:∀s T,Rd_entry_d s T HT→Tree_d W T)(ss:∀s T,Rd_entry_d s T HS→Tree_d W T):
    ∃Ω Q FW V UT US,M.IsOrdinal Ω∧M.IsCartesianProduct J Q w Ω∧Fseq_space_d J w Q FW∧
      M.IsSetFunctionFromTo J UT F V∧M.IsSetFunctionFromTo J US F V∧
      (∀t T,Rd_entry_d t T UT→Tree_d FW T∧∀x,M.IsSetFunctionFromTo J x w w→
        (Tp_projection_d J w w Q FW T x↔VpIterProjected Z w Y W HT G t x))∧
      (∀t T,Rd_entry_d t T US→Tree_d FW T∧∀x,M.IsSetFunctionFromTo J x w w→
        (Tp_projection_d J w w Q FW T x↔VpIterProjected Z w Y W HS G t x)):=by
  obtain ⟨C,cp⟩:=ZF.exists_cartesianProduct Z J I w
  obtain ⟨UY,KY,UG,KG,uf,kf,ur,kr⟩:=vp_iter_index_tables Z pow gf good ne pair ip cp
  have valid i U Kt (iu:Rd_entry_d i U UG)(ik:Rd_entry_d i Kt KG):
      Maximal_d (ℳ:=M) F U∧FilterZF.Cc_d w F U∧M.IsSetFunction J Kt∧
        (∀s T,Rd_entry_d s T Kt→Tree_d W T):=by
    obtain ⟨ic,s,n,tag,t,V,p,p',nv,read⟩:=(ur i U).mp iu
    obtain ⟨s',si,n',nw,p''⟩:=(cp i).mp ic
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M p p''
    obtain ⟨tag',ta,t',tF,p''⟩:=(ip s).mp si
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M p' p''
    obtain ⟨U',u',cc',r'⟩:=(vp_iter_good_iff Z pow).mp (good n V nv) t tF
    have eq:=Z.1.eq_of_same_members U U' fun A=>(read A).trans (r' A).symm
    subst U'
    obtain ⟨_,s',n',tag',t',q,q',kind⟩:=(kr i Kt).mp ik
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M p q
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M p' q'
    refine ⟨u',cc',?_⟩
    rcases kind with h|h
    · obtain rfl:=Z.1.eq_of_same_members Kt HT h.2
      exact ⟨tf.1,tt⟩
    · obtain rfl:=Z.1.eq_of_same_members Kt HS h.2
      exact ⟨sf.1,ss⟩
  obtain ⟨Ω,Q,FW,V,H,oΩ,qp,fs,hf,hread⟩:=avg_actual_indexed_union Z hw dc ord inh yp ws cp uf kf valid
  have za:=(pair z).mpr (.inl rfl)
  have oa:=(pair o).mpr (.inr rfl)
  obtain ⟨UT,utf,utr⟩:=vp_sign_slice Z za ip hf
  obtain ⟨US,usf,usr⟩:=vp_sign_slice Z oa ip hf
  have readTag {tag H₀ U₀:M.Domain}(tagA:M.mem tag A)
      (f0:M.IsSetFunctionFromTo J U₀ F V)
      (r0:∀t T,Rd_entry_d t T U₀↔M.mem t F∧VpSignSlice (M:=M) tag H t T)
      (row:∀Kt,((∀v,M.mem v tag↔M.mem v z)∧(∀v,M.mem v Kt↔M.mem v HT)∨
          (∀v,M.mem v tag↔M.mem v o)∧(∀v,M.mem v Kt↔M.mem v HS))→Kt=H₀):
      ∀t T,Rd_entry_d t T U₀→Tree_d FW T∧∀x,M.IsSetFunctionFromTo J x w w→
        (Tp_projection_d J w w Q FW T x↔VpIterProjected Z w Y W H₀ G t x):=by
    intro t T tT
    obtain ⟨tf,s,sp,sT⟩:=(r0 t T).mp tT
    obtain ⟨tree,pr⟩:=hread s T sT
    refine ⟨tree,fun x xf=>(pr x xf).trans ?_⟩
    constructor
    · rintro ⟨n,i,U,Kt,D,nw,is,iu,ik,du,all⟩
      obtain ⟨_,s',n',tag',t',V,p,p',nv,read⟩:=(ur i U).mp iu
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M is p
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M sp p'
      obtain ⟨_,s',n',tag',t',p'',q'',kind⟩:=(kr i Kt).mp ik
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M is p''
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M sp q''
      obtain rfl:=row Kt kind
      exact ⟨n,V,D,nw,nv,(read D).mp du,all⟩
    · rintro ⟨n,V,D,nw,nv,td,all⟩
      obtain ⟨i,is⟩:=J.total s n
      have ic:=(cp i).mpr ⟨s,hf.input_mem_of_pairMember sT,n,nw,is⟩
      obtain ⟨U,uY,iu⟩:=uf.2.2 i ic
      obtain ⟨Kt,kY,ik⟩:=kf.2.2 i ic
      obtain ⟨_,s',n',tag',t',V',p,p',nv',read⟩:=(ur i U).mp iu
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M is p
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M sp p'
      obtain rfl:=gf.1.2 _ _ _ nv nv'
      obtain ⟨_,s',n',tag',t',p'',q'',kind⟩:=(kr i Kt).mp ik
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M is p''
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M sp q''
      obtain rfl:=row Kt kind
      exact ⟨n,i,U,Kt,D,nw,is,iu,ik,(read D).mpr td,all⟩
  have pos:=readTag za utf utr (fun Kt h=>h.elim (fun h=>Z.1.eq_of_same_members Kt HT h.2)
    (fun h=>(ne (Z.1.eq_of_same_members z o h.1)).elim))
  have neg:=readTag oa usf usr (fun Kt h=>h.elim (fun h=>(ne (Z.1.eq_of_same_members o z h.1).symm).elim)
    (fun h=>Z.1.eq_of_same_members Kt HS h.2))
  exact ⟨Ω,Q,FW,V,UT,US,oΩ,qp,fs,utf,usf,pos,neg⟩

#print axioms vp_actual_avg_sign_family
end UltimateL.HODSeat.RelativeDegree.Vopenka
