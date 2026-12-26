import UBDerivedPureSignSound
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 7000000

def VpIterProjected (w Y W H G t x:M.Domain):Prop:=
  ∃n V A,M.mem n w∧Rd_entry_d n V G∧Rd_entry_d t A V∧∀s,M.mem s A→VpRowProjection Z w Y W H s x

omit Z in
theorem vp_iter_edge_congr {F P X U E E' G n V:M.Domain}
    (edge:∀t q s,ChoiceNext E t q s↔ChoiceNext E' t q s):
    VpIterTable (M:=M) F P X U E G n V↔VpIterTable (M:=M) F P X U E' G n V:=by
  have fiber t A W C:VpIterFiber (M:=M) X E W t A C↔VpIterFiber (M:=M) X E' W t A C:=by
    constructor <;> intro h q
    · exact (h q).trans (and_congr Iff.rfl (exists_congr fun s=>and_congr (edge t q s) Iff.rfl))
    · exact (h q).trans (and_congr Iff.rfl (exists_congr fun s=>and_congr (edge t q s).symm Iff.rfl))
  have large t A W:VpIterLarge (M:=M) X U E W t A↔VpIterLarge (M:=M) X U E' W t A:=by
    exact exists_congr fun C=>and_congr Iff.rfl (fiber t A W C)
  have body t A:VpIterBody (M:=M) F P X U E G n t A↔VpIterBody (M:=M) F P X U E' G n t A:=by
    refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
    exact exists_congr fun m=>exists_congr fun W=>and_congr Iff.rfl (and_congr Iff.rfl (large t A W))
  constructor <;> intro h p
  · exact (h p).trans (exists_congr fun t=>exists_congr fun A=>and_congr Iff.rfl (body t A))
  · exact (h p).trans (exists_congr fun t=>exists_congr fun A=>and_congr Iff.rfl (body t A).symm)

include Z in
theorem vp_iter_pair_sign_exact {w R F X U P L b p0 τT τS τB W Y HT HS VT VS x t0 C0 E P₁ D G t:M.Domain}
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
    (law:VpPairNamesLaw Z P L p0 w R Y W τT τS τB O)(xr:M.mem x R)
    (edge:∀s q v,ChoiceNext E s q v↔M.mem s F∧M.mem q X∧M.mem v F∧Fseq_end_d I w v s q)
    (pow:M.IsPowerSetOf P₁ F)(gf:M.IsSetFunctionFromTo I G w D)
    (iter:∀n V,Rd_entry_d n V G→VpIterTable (M:=M) F P₁ X U E G n V)
    (tc:M.mem t C0)(t0t:M.MemberSubset t0 t):
    (VpIterProjected Z w Y W HT G t x↔VpPureSign Z w F X U P L b τB t x)∧
    (VpIterProjected Z w Y W HS G t x↔¬VpPureSign Z w F X U P L b τB t x):=by
  have p0P:=(pc p0).mpr ⟨t0,C0,p0pair,p0tree⟩
  obtain ⟨Cbase,treebase,subbase⟩:=mathias_reroot Z real.1 space p0tree t0t tc
  obtain ⟨a,ck,_,_⟩:=zf_check_l M Z bp x
  obtain ⟨C,p,ct,sub,ppair,pos,neg⟩:=vp_pure_sign_decides Z real.1 space ult O treebase pc order bp nb ck
  have pp:=(pc p).mpr ⟨t,C,ppair,ct⟩
  have C0sub:M.MemberSubset C C0:=fun s sc=>subbase s (sub s sc)
  have p0p:=(order p p0).mpr ⟨pp,p0P,t,C,t0,C0,ppair,p0pair,t0t,C0sub⟩
  have next {E₀} (edge₀:∀s q v,ChoiceNext E₀ s q v↔M.mem s F∧M.mem q X∧M.mem v F∧Fseq_end_d I w v s q):
      ∀s q,M.mem s F→M.mem q X→∃v,ChoiceNext E₀ s q v:=by
    intro s q sf qx
    obtain ⟨n,nw,fn⟩:=(space s).mp sf
    obtain ⟨m,v,mw,vf,last⟩:=ZF.fseq_end_exists_l I Z real.1 nw fn qx
    exact ⟨v,(edge₀ s q v).mpr ⟨sf,qx,(space v).mpr ⟨m,mw,vf⟩,last⟩⟩
  have good:=vp_finite_iter_all Z real.1 pow gf iter ult cc (next edge)
    (fun s q v h=>((edge s q v).mp h).2.2.1)
    (fun s q v u h j=>fseq_end_rebuild_l I Z.1 ((edge s q v).mp h).2.2.2 ((edge s q u).mp j).2.2.2)
  have Uread {n V} (nv:Rd_entry_d n V G):∃U',Maximal_d (ℳ:=M) F U'∧FilterZF.Cc_d w F U'∧∀A,M.mem A U'↔Rd_entry_d t A V:=
    (vp_iter_good_iff Z pow).mp (good n V nv) t ct.1
  obtain ⟨C',c'F,tc',cr,stay⟩:=vp_mathias_iter_tree_support Z real.1 space pow gf iter ult edge ct
  have noPos (h:¬VpPureSign Z w F X U P L b τB t x) {s} (sc:M.mem s C') : ¬VpRowProjection Z w Y W HT s x:=by
    obtain ⟨sc,ts⟩:=(cr s).mp sc
    exact vp_pure_signed_projection_sound Z count real dc space words ult cc O bp top p0P p0p nt ns nb pc order law ppair ct sc ts ck xr tfn true
      (by simpa using tread) (by simpa using neg h)
  have noNeg (h:VpPureSign Z w F X U P L b τB t x) {s} (sc:M.mem s C') : ¬VpRowProjection Z w Y W HS s x:=by
    obtain ⟨sc,ts⟩:=(cr s).mp sc
    exact vp_pure_signed_projection_sound Z count real dc space words ult cc O bp top p0P p0p nt ns nb pc order law ppair ct sc ts ck xr sfn false
      (by simpa using sread) (by simpa using pos h)
  have atleast:VpIterProjected Z w Y W HT G t x∨VpIterProjected Z w Y W HS G t x:=by
    obtain ⟨E',B,Q,r,rank,bF,all,edge',stable,hit⟩:=vp_pair_dense_attractor Z count real dc space words ult cc O bp top
      p0pair p0tree nt ns nb pc order tfn sfn tread sread law xr
    have iter' n V (nv:Rd_entry_d n V G):VpIterTable (M:=M) F P₁ X U E' G n V:=
      (vp_iter_edge_congr (fun s q v=>(edge s q v).trans (edge' s q v).symm)).mp (iter n V nv)
    obtain ⟨n,nw,tn⟩:=rank.rank.2.2 t (all t ct.1)
    obtain ⟨V,vD,nv⟩:=gf.2.2 n nw
    have reached:=vp_finite_iter_reach Z real.1 pow gf iter' ult (next edge') (fun s q v h=>((edge' s q v).mp h).2.2.1)
      bF rank stable n V nv t ct.1 (.inr ⟨n,tn,.inr (fun _=>Iff.rfl)⟩)
    obtain ⟨U',u',cc',ur⟩:=Uread nv
    obtainₛ A,ar:=⟪s∈B | s∈C'⟫
    have au:=inter_mem_d u'.1 ((ur B).mpr reached) ((ur C').mpr (stay n V nv)) ar
    have each s (sa:M.mem s A):VpRowProjection Z w Y W HT s x∨VpRowProjection Z w Y W HS s x:=by
      obtain ⟨sb,sc⟩:=(ar s).mp sa
      obtain ⟨sc,ts⟩:=(cr s).mp sc
      exact hit s sb (C0sub s sc) (fun v vt=>ts v (t0t v vt))
    by_cases h:VpPureSign Z w F X U P L b τB t x
    · exact .inl ⟨n,V,A,nw,nv,(ur A).mp au,fun s sa=>(each s sa).resolve_right (noNeg h ((ar s).mp sa).2)⟩
    · exact .inr ⟨n,V,A,nw,nv,(ur A).mp au,fun s sa=>(each s sa).resolve_left (noPos h ((ar s).mp sa).2)⟩
  have notPositive (h:¬VpPureSign Z w F X U P L b τB t x):¬VpIterProjected Z w Y W HT G t x:=by
    rintro ⟨n,V,A,nw,nv,ta,all⟩
    obtain ⟨U',u',cc',ur⟩:=Uread nv
    obtain ⟨B,bu,ba,bc⟩:=u'.1.2.2.2 A C' ((ur A).mpr ta) ((ur C').mpr (stay n V nv))
    obtain ⟨s,sb⟩:=u'.2.1 B bu
    exact noPos h (bc s sb) (all s (ba s sb))
  have notNegative (h:VpPureSign Z w F X U P L b τB t x):¬VpIterProjected Z w Y W HS G t x:=by
    rintro ⟨n,V,A,nw,nv,ta,all⟩
    obtain ⟨U',u',cc',ur⟩:=Uread nv
    obtain ⟨B,bu,ba,bc⟩:=u'.1.2.2.2 A C' ((ur A).mpr ta) ((ur C').mpr (stay n V nv))
    obtain ⟨s,sb⟩:=u'.2.1 B bu
    exact noNeg h (bc s sb) (all s (ba s sb))
  exact ⟨⟨fun h=>Classical.byContradiction fun no=>notPositive no h,fun h=>atleast.resolve_right (notNegative h)⟩,
    ⟨fun h yes=>notNegative yes h,fun h=>atleast.resolve_left (notPositive h)⟩⟩

#print axioms vp_iter_edge_congr
#print axioms vp_iter_pair_sign_exact
end UltimateL.HODSeat.RelativeDegree.Vopenka
