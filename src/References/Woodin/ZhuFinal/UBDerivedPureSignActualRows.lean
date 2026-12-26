import UBDerivedActualAvgSigns
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 6500000

include Z in
/-- A single actual ordinary positive/negative tree table for every
good stem of the fixed name condition. Each row is exactly the pure
sign decision set, by taking all internally finite measure iterates.
No Θ bound is assumed for the resulting common ordinary alphabet. -/
theorem vp_pure_sign_actual_rows {w R F X U P L b p0 τT τS τB W Y lam Γ t0 C0 x0:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (real:Baire_d I w R)(dc:Dc_d I w)(space:Fseq_space_d I w X F)(words:Fseq_space_d I w Y W)
    (ol:M.IsOrdinal lam)(gp:M.IsCartesianProduct I Γ lam lam)(yp:M.IsCartesianProduct I Y w Γ)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0pair:KPair_d M p0 t0 C0)(p0tree:MathiasTree Z w F X U t0 C0)
    (nt:Name_d M P τT)(ns:Name_d M P τS)(nb:Name_d M P τB)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (law:VpPairNamesLaw Z P L p0 w R Y W τT τS τB O)(xR:M.mem x0 R):
    ∃Ω Q FW V UT US Good,M.IsOrdinal Ω∧M.IsCartesianProduct I Q w Ω∧Fseq_space_d I w Q FW∧
      M.IsSetFunctionFromTo I UT F V∧M.IsSetFunctionFromTo I US F V∧
      (∀t T,Rd_entry_d t T UT→Tree_d FW T)∧(∀t T,Rd_entry_d t T US→Tree_d FW T)∧
      M.MemberSubset Good F∧(∀t,M.mem t Good↔M.mem t C0∧M.MemberSubset t0 t)∧
      (∀t T,Rd_entry_d t T UT→M.mem t Good→∀x,M.mem x R→
        (Tp_projection_d I w w Q FW T x↔VpPureSign Z w F X U P L b τB t x))∧
      (∀t T,Rd_entry_d t T US→M.mem t Good→∀x,M.mem x R→
        (Tp_projection_d I w w Q FW T x↔¬VpPureSign Z w F X U P L b τB t x)):=by
  have p0P:=(pc p0).mpr ⟨t0,C0,p0pair,p0tree⟩
  obtain ⟨DT,HT,tfn,tread⟩:=vp_pure_node_family Z w F X U P L b p0 τT W
  obtain ⟨DS,HS,sfn,sread⟩:=vp_pure_node_family Z w F X U P L b p0 τS W
  have ttree t T (tT:Rd_entry_d t T HT):Tree_d W T:=vp_pure_nodes_tree Z count O bp top p0P nt (tread t T tT) (by
    intro G gen p0g e ground T' tv
    obtain ⟨S',sv⟩:=name_value_l (R:=L) (z:=P) (U:=G) ns
    obtain ⟨B',bv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nb
    exact (law G gen p0g e ground T' S' B' tv sv bv).1)
  have stree t T (tT:Rd_entry_d t T HS):Tree_d W T:=vp_pure_nodes_tree Z count O bp top p0P ns (sread t T tT) (by
    intro G gen p0g e ground S' sv
    obtain ⟨T',tv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nt
    obtain ⟨B',bv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nb
    exact (law G gen p0g e ground T' S' B' tv sv bv).2.1)
  obtain ⟨D,du⟩:=KP.exists_unionOfTwo K DT DS
  have tf:M.IsSetFunctionFromTo I HT F D:=⟨tfn.1,tfn.2.1,fun t tf=>by
    obtain ⟨T,Td,tT⟩:=tfn.2.2 t tf
    exact ⟨T,(du T).mpr (.inl Td),tT⟩⟩
  have sf:M.IsSetFunctionFromTo I HS F D:=⟨sfn.1,sfn.2.1,fun t tf=>by
    obtain ⟨T,Td,tT⟩:=sfn.2.2 t tf
    exact ⟨T,(du T).mpr (.inr Td),tT⟩⟩
  obtain ⟨z,ze,zw⟩:=real.1.1.1
  have ne:z≠w:=fun eq=>ze z (eq.symm ▸ zw)
  obtain ⟨A,ap⟩:=KP.exists_pair K z w
  obtain ⟨I0,ip⟩:=ZF.exists_cartesianProduct Z I A F
  obtain ⟨Λ,Q0,FW0,B,RT,RS,oΛ,qp0,fs0,rtf,rsf,rtt,rss,rte,rse⟩:=
    vp_recode_signed_pair Z real.1 ol gp yp words ne ap ip tf sf ttree stree
  obtain ⟨E,edge⟩:=mathias_next_graph Z real.1 space
  obtain ⟨P₁,C,D1,G,pow,prod,pd,gf,iter⟩:=vp_finite_iter_table Z (F:=F) (X:=X) (U:=U) (E:=E) real.1
  have next s q (sf:M.mem s F)(qx:M.mem q X):∃v,ChoiceNext E s q v:=by
    obtain ⟨n,nw,fn⟩:=(space s).mp sf
    obtain ⟨m,v,mw,vf,last⟩:=ZF.fseq_end_exists_l I Z real.1 nw fn qx
    exact ⟨v,(edge s q v).mpr ⟨sf,qx,(space v).mpr ⟨m,mw,vf⟩,last⟩⟩
  have good:=vp_finite_iter_all Z real.1 pow gf iter ult cc next
    (fun s q v h=>((edge s q v).mp h).2.2.1)
    (fun s q v u h j=>fseq_end_rebuild_l I Z.1 ((edge s q v).mp h).2.2.2 ((edge s q u).mp j).2.2.2)
  have exact_sign t x (tc:M.mem t C0)(t0t:M.MemberSubset t0 t)(xr:M.mem x R):=
    vp_iter_pair_sign_exact Z count real dc space words ult cc O bp top p0pair p0tree nt ns nb pc order
      tf sf tread sread law xr edge pow gf iter tc t0t
  have inh:∃a,M.mem a Λ:=by
    have eq:=exact_sign t0 x0 p0tree.2.1 (fun _ h=>h) xR
    have hit:VpIterProjected Z w Y W HT G t0 x0∨VpIterProjected Z w Y W HS G t0 x0:=by
      by_cases h:VpPureSign Z w F X U P L b τB t0 x0
      · exact .inl (eq.1.mpr h)
      · exact .inr (eq.2.mpr h)
    have lift {H H'} (rel:∀s x,VpRowProjection Z w Q0 FW0 H' s x↔VpRowProjection Z w Y W H s x)
        (hit:VpIterProjected Z w Y W H G t0 x0):∃a,M.mem a Λ:=by
      obtain ⟨n,V,A,nw,nv,ta,all⟩:=hit
      obtain ⟨U',u',cc',ur⟩:=(vp_iter_good_iff Z pow).mp (good n V nv) t0 p0tree.1
      obtain ⟨s,sa⟩:=u'.2.1 A ((ur A).mpr ta)
      obtain ⟨T,sT,b,bf,br,bx⟩:=(rel s x0).mpr (all s sa)
      obtain ⟨v,vQ,zv⟩:=bf.2.2 z zw
      obtain ⟨i,iw,a,aL,pair⟩:=(qp0 v).mp vQ
      exact ⟨a,aL⟩
    exact hit.elim (lift rte) (lift rse)
  obtain ⟨Ω,Q,FW,V,UT,US,oΩ,qp,fs,utf,usf,utr,usr⟩:=vp_actual_avg_sign_family Z real.1 dc oΛ inh qp0 fs0 pow gf good ne ap ip rtf rsf rtt rss
  have rewire {H H'} (rel:∀s x,VpRowProjection Z w Q0 FW0 H' s x↔VpRowProjection Z w Y W H s x) t x:
      VpIterProjected Z w Q0 FW0 H' G t x↔VpIterProjected Z w Y W H G t x:=by
    constructor
    · rintro ⟨n,V,A,nw,nv,at',all⟩
      exact ⟨n,V,A,nw,nv,at',fun s sa=>(rel s x).mp (all s sa)⟩
    · rintro ⟨n,V,A,nw,nv,at',all⟩
      exact ⟨n,V,A,nw,nv,at',fun s sa=>(rel s x).mpr (all s sa)⟩
  obtainₛ Good,gr:=⟪t∈C0 | t0⊆t⟫
  refine ⟨Ω,Q,FW,V,UT,US,Good,oΩ,qp,fs,utf,usf,fun t T h=>(utr t T h).1,fun t T h=>(usr t T h).1,
    fun t tg=>(p0tree.2.2.1 t ((gr t).mp tg).1).1,gr,?_,?_⟩
  · intro t T tT tg x xr
    obtain ⟨tc,t0t⟩:=(gr t).mp tg
    exact ((utr t T tT).2 x ((real.2 x).mp xr)).trans ((rewire rte t x).trans (exact_sign t x tc t0t xr).1)
  · intro t T tT tg x xr
    obtain ⟨tc,t0t⟩:=(gr t).mp tg
    exact ((usr t T tT).2 x ((real.2 x).mp xr)).trans ((rewire rse t x).trans (exact_sign t x tc t0t xr).2)

#print axioms vp_pure_sign_actual_rows
end UltimateL.HODSeat.RelativeDegree.Vopenka
