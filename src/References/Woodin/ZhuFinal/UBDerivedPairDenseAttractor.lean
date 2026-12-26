import UBDerivedPairDenseRefinement
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate VpPairDenseCond / vp_pair_dense_cond_m (P L p0 w Y W HT HS p x) in M using Z,Z.1,I :=
  ⟪(¬∃q∈P,rd_entry0_sat_l(q,p,L)∧rd_entry0_sat_l(q,p0,L))∨
    ∃t C,kpair0_sat_l(p,t,C)∧(VpRowProjection(w,Y,W,HT,t,x)∨VpRowProjection(w,Y,W,HS,t,x))⟫

include Z in
theorem vp_pair_dense_attractor {w R F X U P L b p0 τT τS τB W Y HT HS VT VS x t0 C0:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (real:Baire_d I w R)(dc:Dc_d I w)(space:Fseq_space_d I w X F)(words:Fseq_space_d I w Y W)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0pair:KPair_d M p0 t0 C0)(p0tree:MathiasTree Z w F X U t0 C0)
    (nt:Name_d M P τT)(ns:Name_d M P τS)(nb:Name_d M P τB)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (tfn:M.IsSetFunctionFromTo I HT F VT)(sfn:M.IsSetFunctionFromTo I HS F VS)
    (tread:∀t T,Rd_entry_d t T HT→VpPureNodeTree Z w F X U P L b p0 τT t W T)
    (sread:∀t S,Rd_entry_d t S HS→VpPureNodeTree Z w F X U P L b p0 τS t W S)
    (law:VpPairNamesLaw Z P L p0 w R Y W τT τS τB O)(xr:M.mem x R):
    ∃E B Q r,RankedULarge Z F X U E B Q w r∧M.MemberSubset B F∧
      (∀t,M.mem t F→M.mem t Q)∧
      (∀t q s,ChoiceNext E t q s↔M.mem t F∧M.mem q X∧M.mem s F∧Fseq_end_d I w s t q)∧
      (∀t,M.mem t B→∃A,M.mem A U∧∀q s,M.mem q A→ChoiceNext E t q s→M.mem s B)∧
      (∀t,M.mem t B→M.mem t C0→M.MemberSubset t0 t→
         VpRowProjection Z w Y W HT t x∨VpRowProjection Z w Y W HS t x):=by
  have p0P:=(pc p0).mpr ⟨t0,C0,p0pair,p0tree⟩
  obtainₛ D,dr:=⟪p∈P | VpPairDenseCond(P,L,p0,w,Y,W,HT,HS,p,x)⟫ using I
  have dense:Dense_set_d M P L P D:=by
    refine ⟨fun p pd=>?_,?_⟩
    · exact ⟨((dr p).mp pd).1,fun eq=>KP.mem_irrefl_d K P (eq ▸ ((dr p).mp pd).1)⟩
    · intro p pp ne
      by_cases bad:¬∃q,M.mem q P∧Rd_entry_d q p L∧Rd_entry_d q p0 L
      · refine ⟨p,⟨pp,ne,O.1 p pp⟩,(dr p).mpr ⟨pp,.inl bad⟩⟩
      · obtain ⟨q,qq,qp,q0⟩:=Classical.not_not.mp bad
        obtain ⟨r,t,C,rq,rpair,ct,hit⟩:=vp_actual_pair_refines_to_rows Z count real dc space ult cc O bp top
          p0P qq q0 nt ns nb pc order tfn sfn tread sread law xr
        have rp:=O.2 r q p rq.1 qq pp rq.2.2 qp
        exact ⟨r,⟨rq.1,rq.2.1,rp⟩,(dr r).mpr ⟨rq.1,.inr ⟨t,C,rpair,hit⟩⟩⟩
  obtain ⟨E,B,Q,r,P₁,G,rank,edge,br,all,pow,gf,step,qr⟩:=vp_mathias_dense_finite_rank Z real.1 space ult cc pc order dense
  refine ⟨E,B,Q,r,rank,fun t tb=>((br t).mp tb).1,all,edge,?_,?_⟩
  · intro t tb
    obtain ⟨tf,p,pD,C,pair,ct⟩:=(br t).mp tb
    obtain ⟨pp,kind⟩:=(dr p).mp pD
    rcases kind with bad|⟨s,C',pair',hit⟩
    · obtain ⟨A,au,sons⟩:=ct.2.2.2.2 t ct.2.1 (fun _ h=>h)
      refine ⟨A,au,fun q s qa next=>?_⟩
      obtain ⟨qx,v,vc,vf,ve⟩:=(sons q).mp qa
      obtain rfl:=fseq_end_rebuild_l I Z.1 ((edge t q s).mp next).2.2.2 ve
      obtain ⟨V,vt,sub⟩:=mathias_reroot Z real.1 space ct (ve.subset_l I) vc
      obtain ⟨r,rpair⟩:=I.total s V
      have rp:=(pc r).mpr ⟨s,V,rpair,vt⟩
      have le:=(order r p).mpr ⟨rp,pp,s,V,t,C,rpair,pair,ve.subset_l I,sub⟩
      have bad':¬∃q,M.mem q P∧Rd_entry_d q r L∧Rd_entry_d q p0 L:=by
        rintro ⟨q,qq,qr,q0⟩
        exact bad ⟨q,qq,O.2 q r p qq rp pp qr le,q0⟩
      exact (br s).mpr ⟨vf,r,(dr r).mpr ⟨rp,.inl bad'⟩,V,rpair,vt⟩
    · obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair pair'
      have lift {H V τ}(nt:Name_d M P τ)(hf:M.IsSetFunctionFromTo I H F V)
          (read:∀t T,Rd_entry_d t T H→VpPureNodeTree Z w F X U P L b p0 τ t W T)
          (h:VpRowProjection Z w Y W H t x)
          (sign:∀s,VpRowProjection Z w Y W H s x→VpRowProjection Z w Y W HT s x∨VpRowProjection Z w Y W HS s x):
          ∃A,M.mem A U∧∀q s,M.mem q A→ChoiceNext E t q s→M.mem s B:=by
        obtain ⟨A,au,st⟩:=vp_local_projection_stable Z count real.1 dc space words ult cc O bp top p0P nt pc order edge hf read h
        refine ⟨A,au,fun q s qa next=>?_⟩
        have sf:=((edge t q s).mp next).2.2.1
        obtain ⟨V,vt⟩:=mathias_whole_tree Z real.1 space ult sf
        obtain ⟨p,pair⟩:=I.total s V
        have pp:=(pc p).mpr ⟨s,V,pair,vt⟩
        exact (br s).mpr ⟨sf,p,(dr p).mpr ⟨pp,.inr ⟨s,V,pair,sign s (st q s qa next)⟩⟩,V,pair,vt⟩
      exact hit.elim (fun h=>lift nt tfn tread h (fun _=>Or.inl)) (fun h=>lift ns sfn sread h (fun _=>Or.inr))
  · intro t tb tc t0t
    obtain ⟨tf,p,pD,C,pair,ct⟩:=(br t).mp tb
    obtain ⟨pp,kind⟩:=(dr p).mp pD
    rcases kind with bad|⟨s,C',pair',hit⟩
    · obtain ⟨D,dt,sub⟩:=mathias_reroot Z real.1 space p0tree t0t tc
      obtain ⟨r,rpair⟩:=I.total t D
      have rp:=(pc r).mpr ⟨t,D,rpair,dt⟩
      have r0:=(order r p0).mpr ⟨rp,p0P,t,D,t0,C0,rpair,p0pair,t0t,sub⟩
      obtain ⟨q,qp,qr⟩:=vp_same_stem_compatible Z ult pc order pair rpair ct dt
      exact (bad ⟨q,qp.1,qp.2.2,O.2 q r p0 qp.1 rp p0P qr.2.2 r0⟩).elim
    · obtain ⟨rfl,rfl⟩:=kpair_injective_l M pair pair'
      exact hit

#print axioms vp_pair_dense_attractor
end UltimateL.HODSeat.RelativeDegree.Vopenka
