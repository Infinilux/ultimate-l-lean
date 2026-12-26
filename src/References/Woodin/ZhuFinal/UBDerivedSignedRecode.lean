import UBDerivedIterIndexTables
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem vp_recode_signed_pair {w lam Γ Y W F D HT HS z o A I:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)
    (gp:M.IsCartesianProduct J Γ lam lam)(yp:M.IsCartesianProduct J Y w Γ)(words:Fseq_space_d J w Y W)
    (ne:z≠o)(pair:Pair_d M A z o)(ip:M.IsCartesianProduct J I A F)
    (tf:M.IsSetFunctionFromTo J HT F D)(sf:M.IsSetFunctionFromTo J HS F D)
    (tt:∀s T,Rd_entry_d s T HT→Tree_d W T)(ss:∀s T,Rd_entry_d s T HS→Tree_d W T):
    ∃Λ Q FW B RT RS,M.IsOrdinal Λ∧M.IsCartesianProduct J Q w Λ∧Fseq_space_d J w Q FW∧
      M.IsSetFunctionFromTo J RT F B∧M.IsSetFunctionFromTo J RS F B∧
      (∀s T,Rd_entry_d s T RT→Tree_d FW T)∧(∀s T,Rd_entry_d s T RS→Tree_d FW T)∧
      (∀s x,VpRowProjection Z w Q FW RT s x↔VpRowProjection Z w Y W HT s x)∧
      (∀s x,VpRowProjection Z w Q FW RS s x↔VpRowProjection Z w Y W HS s x):=by
  obtain ⟨H,hf,hr⟩:=vp_combined_sign_table Z ne pair ip tf sf
  have tree h T (ht:Rd_entry_d h T H):Tree_d W T:=by
    obtain ⟨_,tag,t,p,kind⟩:=(hr h T).mp ht
    exact kind.elim (fun h=>tt t T h.2) (fun h=>ss t T h.2)
  obtain ⟨Λ,Q,FW,B,H',ol',qp,fs,h'f,recode⟩:=avg_recode_product_family Z hw ol ol gp yp words hf tree
  have za:=(pair z).mpr (.inl rfl)
  have oa:=(pair o).mpr (.inr rfl)
  obtain ⟨RT,rtf,rtr⟩:=vp_sign_slice Z za ip h'f
  obtain ⟨RS,rsf,rsr⟩:=vp_sign_slice Z oa ip h'f
  have relate {tag H₀ H₁ :M.Domain}(tagA:M.mem tag A)
      (f0:M.IsSetFunctionFromTo J H₀ F D)(f1:M.IsSetFunctionFromTo J H₁ F B)
      (orig:∀i t T,KPair_d M i tag t→Rd_entry_d t T H₀→Rd_entry_d i T H)
      (r1:∀t T,Rd_entry_d t T H₁↔M.mem t F∧VpSignSlice (M:=M) tag H' t T):
      (∀s T,Rd_entry_d s T H₁→Tree_d FW T)∧∀s x,VpRowProjection Z w Q FW H₁ s x↔VpRowProjection Z w Y W H₀ s x:=by
    have row s T (sT:Rd_entry_d s T H₁):∃U,Rd_entry_d s U H₀∧Tree_d FW T∧
        ∀x,Tp_projection_d J w w Q FW T x↔Tp_projection_d J w w Y W U x:=by
      obtain ⟨sf,i,p,iT⟩:=(r1 s T).mp sT
      obtain ⟨U,uD,sU⟩:=f0.2.2 s sf
      obtain ⟨tt,read⟩:=recode i U T (orig i s U p sU) iT
      exact ⟨U,sU,tt,read⟩
    refine ⟨fun s T st=>(row s T st).choose_spec.2.1,?_⟩
    intro s x
    constructor
    · rintro ⟨T,st,tx⟩
      obtain ⟨U,sU,tt,read⟩:=row s T st
      exact ⟨U,sU,(read x).mp tx⟩
    · rintro ⟨U,sU,ux⟩
      obtain ⟨T,tB,st⟩:=f1.2.2 s (f0.input_mem_of_pairMember sU)
      obtain ⟨U',su,tt,read⟩:=row s T st
      obtain rfl:=f0.1.2 _ _ _ sU su
      exact ⟨T,st,(read x).mpr ux⟩
  have pos:=relate za tf rtf (fun i t T p tT=>(hr i T).mpr
    ⟨(ip i).mpr ⟨z,za,t,tf.input_mem_of_pairMember tT,p⟩,z,t,p,.inl ⟨fun _=>Iff.rfl,tT⟩⟩) rtr
  have neg:=relate oa sf rsf (fun i t T p tT=>(hr i T).mpr
    ⟨(ip i).mpr ⟨o,oa,t,sf.input_mem_of_pairMember tT,p⟩,o,t,p,.inr ⟨fun _=>Iff.rfl,tT⟩⟩) rsr
  exact ⟨Λ,Q,FW,B,RT,RS,ol',qp,fs,rtf,rsf,pos.1,neg.1,pos.2,neg.2⟩

#print axioms vp_recode_signed_pair
end UltimateL.HODSeat.RelativeDegree.Vopenka
