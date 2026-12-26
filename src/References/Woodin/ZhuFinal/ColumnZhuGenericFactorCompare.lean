import ColumnZhuInvariantCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M E:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
/-- An actual set of degrees is measure-one iff the corresponding
fiber-saturated real set contains a positive generic body. -/
theorem zhu_generic_degree_large {e:FullMap M E} {R D b C U P L A:M.Domain} {H:E.Domain}
    (B:ZhuDegreeData Z R D b C)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (ul:Maximal_d (ℳ:=M) D U) (cone:ZhuConeMeasure (M:=M) D C U)
    (sub:M.MemberSubset A D):
    M.mem A U↔∃p,E.mem (e.map p) H∧∀x,M.mem x p→∃d,M.mem d A∧Rd_entry_d x d b:=by
  constructor
  · intro au
    obtain ⟨_,d,dd,law⟩:=(cone A).mp au
    obtain ⟨p,pg,hit⟩:=zhu_generic_hits_cone Z B dd pc order gen
    refine ⟨p,pg,fun x xp=>?_⟩
    obtain ⟨u,ud,xu,du⟩:=hit x xp
    exact ⟨u,law u ud du,xu⟩
  · rintro ⟨p,pg,hit⟩
    obtain ⟨S,pow⟩:=ZF.exists_powerSet Z D
    obtainₛ Kc,kr := ⟪d ∈ D | ¬ d ∈ A⟫
    have co:Cm_d D A Kc:=kr
    rcases maximal_decides_d K pow ul sub co with yes|no
    · exact yes
    · obtain ⟨_,d,dd,law⟩:=(cone Kc).mp no
      obtain ⟨x,xp,u,ud,xu,du⟩:=((pc p).mp (gen.proper p pg).1).2 d dd
      obtain ⟨v,va,xv⟩:=hit x xp
      have uv:=B.map.1.2 x u v xu xv
      exact (((kr u).mp (law u ud du)).2 (uv.symm ▸ va)).elim

include Z in
theorem zhu_generic_factor_compare {e:FullMap M E} {R D b C U P L f g h t γ:M.Domain} {H:E.Domain}
    (B:ZhuDegreeData Z R D b C)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (ul:Maximal_d (ℳ:=M) D U) (cone:ZhuConeMeasure (M:=M) D C U)
    (hf:M.IsSetFunctionFromTo J h D γ) (tf:M.IsSetFunctionFromTo J t D γ)
    (fac:ZhuFactor (M:=M) b f h) (gac:ZhuFactor (M:=M) b g t):
    (Rp_eq_d γ U h t↔ZhuGenericEq e H f g)∧
    ((∃A,M.mem A U∧∀d,M.mem d A→Rq_point_d γ h t d)↔ZhuGenericLt e H f g):=by
  obtainₛ A,ar := ⟪d ∈ D | ∃i ∈ γ,rd_entry0_sat_l(d,i,h)∧rd_entry0_sat_l(d,i,t)⟫
  obtainₛ V,vr := ⟪d ∈ D | Rq_point_d(γ,h,t,d)⟫
  have aSub:M.MemberSubset A D:=fun d da=>((ar d).mp da).1
  have vSub:M.MemberSubset V D:=fun d dv=>((vr d).mp dv).1
  have ae:Rp_eq_d γ U h t↔M.mem A U:=by
    constructor
    · rintro ⟨S,su,law⟩
      exact ul.1.2.2.1 _ _ su (fun d ds=>by
        obtain ⟨i,ig,hi,ti⟩:=law d ds
        exact (ar d).mpr ⟨hf.input_mem_of_pairMember hi,i,ig,hi,ti⟩) aSub
    · intro au
      exact ⟨A,au,fun d da=>((ar d).mp da).2⟩
  have ve:(∃S,M.mem S U∧∀d,M.mem d S→Rq_point_d γ h t d)↔M.mem V U:=by
    constructor
    · rintro ⟨S,su,law⟩
      exact ul.1.2.2.1 _ _ su (fun d ds=>by
        obtain ⟨i,ig,j,jg,hi,tj,ij⟩:=law d ds
        exact (vr d).mpr ⟨hf.input_mem_of_pairMember hi,i,ig,j,jg,hi,tj,ij⟩) vSub
    · intro vu
      exact ⟨V,vu,fun d dv=>((vr d).mp dv).2⟩
  constructor
  · refine ae.trans ((zhu_generic_degree_large Z B pc order gen ul cone aSub).trans ?_)
    constructor
    · rintro ⟨p,pg,hit⟩
      refine ⟨p,pg,fun x xp=>?_⟩
      obtain ⟨d,da,xd⟩:=hit x xp
      obtain ⟨_,i,ig,hi,ti⟩:=(ar d).mp da
      exact ⟨i,(fac x d i xd).mpr hi,(gac x d i xd).mpr ti⟩
    · rintro ⟨p,pg,eq⟩
      refine ⟨p,pg,fun x xp=>?_⟩
      obtain ⟨d,dd,xd⟩:=B.map.2.2 x (((pc p).mp (gen.proper p pg).1).1 x xp)
      obtain ⟨i,fi,gi⟩:=eq x xp
      have hi:=(fac x d i xd).mp fi
      exact ⟨d,(ar d).mpr ⟨dd,i,hf.output_mem_of_pairMember hi,hi,(gac x d i xd).mp gi⟩,xd⟩
  · refine ve.trans ((zhu_generic_degree_large Z B pc order gen ul cone vSub).trans ?_)
    constructor
    · rintro ⟨p,pg,hit⟩
      refine ⟨p,pg,fun x xp=>?_⟩
      obtain ⟨d,dv,xd⟩:=hit x xp
      obtain ⟨_,i,ig,j,jg,hi,tj,ij⟩:=(vr d).mp dv
      exact ⟨i,j,(fac x d i xd).mpr hi,(gac x d j xd).mpr tj,ij⟩
    · rintro ⟨p,pg,lt⟩
      refine ⟨p,pg,fun x xp=>?_⟩
      obtain ⟨d,dd,xd⟩:=B.map.2.2 x (((pc p).mp (gen.proper p pg).1).1 x xp)
      obtain ⟨i,j,fi,gj,ij⟩:=lt x xp
      have hi:=(fac x d i xd).mp fi
      have tj:=(gac x d j xd).mp gj
      exact ⟨d,(vr d).mpr ⟨dd,i,hf.output_mem_of_pairMember hi,j,tf.output_mem_of_pairMember tj,hi,tj,ij⟩,xd⟩

#print axioms zhu_generic_degree_large
#print axioms zhu_generic_factor_compare
end UltimateL.RouteCol
