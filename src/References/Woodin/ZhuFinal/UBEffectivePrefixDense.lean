import UBEffectiveGenericReal
import UBPositiveGenericPrefix
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate EffPrefixBody / effPrefixBody_m (R F N T s p) in M using J :=
  ⟪∀y,y∈p↔y∈R∧∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)∧s⊆t⟫

include Z in
theorem eff_prefix_table {R F N T:M.Domain}:
    ∃Kp A,M.IsSetFunctionFromTo J Kp F A∧
    ∀s p,Rd_entry_d s p Kp↔M.mem s F∧EffPrefixBody Z R F N T s p:=by
  obtainₛ A,ar:=⟪𝒫(R)⟫
  obtainₛ (point) Kp,kf,kr:=⟪s∈F ↦ p∈A | EffPrefixBody(R,F,N,T,s,p)⟫ using J
  case value=>
    intro s sf
    obtainₛ p,pr:=⟪y∈R | ∃x∈R,∃t∈R,Rp_d(N,y,x,t)∧branch_sat_l(F,T,t)∧s⊆t⟫ using J
    exact ⟨p,(ar p).mpr (fun y yp=>((pr y).mp yp).1),pr,fun q qr=>Z.1.eq_of_same_members _ _ fun y=>(pr y).trans (qr y).symm⟩
  exact ⟨Kp,A,kf,kr⟩

include Z in
theorem eff_prefix_mono {R F N T s u p q:M.Domain}
    (ps:EffPrefixBody Z R F N T s p)(qu:EffPrefixBody Z R F N T u q)
    (sub:M.MemberSubset s u):M.MemberSubset q p:=by
  intro y yq
  obtain ⟨yr,x,xr,t,tr,rp,br,ut⟩:=(qu y).mp yq
  exact (ps y).mpr ⟨yr,x,xr,t,tr,rp,br,fun a as'=>ut a (sub a as')⟩

theorem eff_positive_upward {R D b C P L p q:M.Domain}{G:M.Domain→Prop}
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P G)(pg:G p)(sub:M.MemberSubset p q)(qr:M.MemberSubset q R):G q:=by
  have pp: M.mem p P:=(gen.proper p pg).1
  have qp:M.mem q P:=(pc q).mpr ⟨qr,fun d dd=>by
    obtain ⟨x,xp,v,vd,xv,dv⟩:=((pc p).mp pp).2 d dd
    exact ⟨x,sub x xp,v,vd,xv,dv⟩⟩
  exact gen.upward p q pg qp ((order p q).mpr ⟨pp,qp,sub⟩)

include Z in
/-- Every accepted paired witness prefix has a genuine accepted next prefix.
The cover is an actual omega-indexed relation, NOT a meta-level choice
of an analytic witness for each real. -/
theorem eff_prefix_next {w R F N T idx Kp A D b C U P L s p:M.Domain}{G:M.Domain→Prop}
    (real:Baire_d J w R)(space:Fseq_space_d J w w F)(num:Gs_number_d J w F idx)
    (B:ZhuDegreeData Z R D b C)(ul:Maximal_d (ℳ:=M) D U)(cc:Cc_d w D U)
    (cone:ZhuConeMeasure (M:=M) D C U)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P G)
    (kf:M.IsSetFunctionFromTo J Kp F A)
    (kr:∀s p,Rd_entry_d s p Kp↔M.mem s F∧EffPrefixBody Z R F N T s p)
    (sp:Rd_entry_d s p Kp)(pg:G p):
    ∃u q n m,M.mem u F∧Rd_entry_d u q Kp∧G q∧M.mem n w∧M.mem m w∧
      M.IsSetFunctionFromTo J s n w∧M.IsSetFunctionFromTo J u m w∧M.SuccessorOf m n∧M.MemberSubset s u:=by
  obtain ⟨sf,ps⟩:=(kr s p).mp sp
  obtain ⟨n,nw,sn⟩:=(space s).mp sf
  obtain ⟨m,succ,mw⟩:=real.1.1.2 n nw
  have nm:M.MemberSubset n m:=fun i hi=>(succ i).mpr (.inl hi)
  obtainₛ V,uv:=⟪R ∪ w⟫
  obtainₛ D0,_rel,dr:=⟪y,i∈V | ∃u∈F,Fn0_d(m,w,u)∧s⊆u∧rd_entry0_sat_l(u,i,idx)∧∃q,rd_entry0_sat_l(u,q,Kp)∧y∈q⟫ using J
  have cover y (yp:M.mem y p):∃i,M.mem i w∧Rd_entry_d y i D0:=by
    obtain ⟨yr,x,xr,t,tr,rp,br,st⟩:=(ps y).mp yp
    obtainₛ u,cut:=⟪t ↾ m⟫ using J
    have uf:=cut.isSetFunctionFromTo ((real.2 t).mp tr) ((real.1.isOrdinal K).transitive m mw)
    have su:=ds_prefix_mono_l J sn uf.1 ((ds_restrict_iff_l J sn ((real.2 t).mp tr).1).mpr st) cut nm
    have uF: M.mem u F:=(space u).mpr ⟨m,mw,uf⟩
    obtain ⟨i,iw,ui⟩:=num.function.1.2.2 u uF
    obtain ⟨q,qa,uq⟩:=kf.2.2 u uF
    have yq:=(((kr u q).mp uq).2 y).mpr ⟨yr,x,xr,t,tr,rp,br,(ds_restrict_iff_l J uf ((real.2 t).mp tr).1).mp cut⟩
    exact ⟨i,iw,(dr y i).mpr ⟨(uv y).mpr (.inl yr),(uv i).mpr (.inr iw),u,uF,fn0_of_function_l K uf,su,ui,q,uq,yq⟩⟩
  obtain ⟨i,iw,q0,qg,hit⟩:=zhu_generic_countable_section Z B ul cc cone pc order gen pg cover
  obtain ⟨d,dd⟩:=B.nonempty
  obtain ⟨y,yq,_,_,_,_⟩:=((pc q0).mp (gen.proper q0 qg).1).2 d dd
  obtain ⟨_,_,u,uF,um,su,ui,q,uq,yuq⟩:=(dr y i).mp (hit y yq)
  have q0sub:M.MemberSubset q0 q:=by
    intro v vq
    obtain ⟨_,_,u',u'F,_,_,u'i,q',u'q',vq'⟩:=(dr v i).mp (hit v vq)
    have eq:u'=u:=num.function.2 u' u i u'i ui
    subst u'
    exact kf.1.2 u q' q u'q' uq ▸ vq'
  have qR:M.MemberSubset q R:=fun y yq=>((((kr u q).mp uq).2 y).mp yq).1
  exact ⟨u,q,n,m,uF,uq,eff_positive_upward pc order gen qg q0sub qR,nw,mw,sn,fn0_function_l K um,succ,su⟩

#print axioms eff_prefix_next
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
