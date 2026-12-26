import ColumnZhuEffectiveTermCoverage
import YesMetaZFC.SetTheory.RankImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4200000

include Z in
theorem eff_term_pair_rank {H α f p a b i j k:M.Domain}
    (tr:M.TransitiveSet H)(oα:M.IsOrdinal α)(ff:M.IsSetFunctionFromTo J f H α)
    (rank:∀x δ,Rd_entry_d x δ f↔M.mem x H∧Rk_d J x δ)
    (pa:KPair_d M p a b)(ai:Rd_entry_d a i f)(bj:Rd_entry_d b j f)(pk:Rd_entry_d p k f):
    M.mem i k∧M.mem j k:=by
  obtain ⟨t,tp,at'⟩:=(kpair_union_l M pa a).mpr (.inl rfl)
  obtain ⟨s,sp,bs⟩:=(kpair_union_l M pa b).mpr (.inr rfl)
  have ph:=ff.input_mem_of_pairMember pk
  obtain ⟨u,uα,tu⟩:=ff.2.2 t (tr p ph t tp)
  obtain ⟨v,vα,sv⟩:=ff.2.2 s (tr p ph s sp)
  have iu:=ZF.rk_member_l J Z ((rank a i).mp ai).2 ((rank t u).mp tu).2 at'
  have uk:=ZF.rk_member_l J Z ((rank t u).mp tu).2 ((rank p k).mp pk).2 tp
  have jv:=ZF.rk_member_l J Z ((rank b j).mp bj).2 ((rank s v).mp sv).2 bs
  have vk:=ZF.rk_member_l J Z ((rank s v).mp sv).2 ((rank p k).mp pk).2 sp
  exact ⟨(oα.mem (ff.output_mem_of_pairMember pk)).transitive u uk i iu,
    (oα.mem (ff.output_mem_of_pairMember pk)).transitive v vk j jv⟩

set_predicate EffTermDisagree / effTermDisagree_m (C D G u) in M :=
  ⟪∃x∈C,(rd_entry0_sat_l(u,x,D)∧¬rd_entry0_sat_l(u,x,G))∨
         (rd_entry0_sat_l(u,x,G)∧¬rd_entry0_sat_l(u,x,D))⟫

include Z in
theorem eff_term_step_lower {w H C h y p D G u x α f δ:M.Domain}
    (tr:M.TransitiveSet H)(oα:M.IsOrdinal α)(ff:M.IsSetFunctionFromTo J f H α)
    (rank:∀a i,Rd_entry_d a i f↔M.mem a H∧Rk_d J a i)
    (ur:Rd_entry_d u δ f)
    (agree:∀a i,Rd_entry_d a i f→M.mem i δ→∀v,M.mem v C→(Rd_entry_d a v D↔Rd_entry_d a v G))
    (step:EffTermStep w H C h y p D u x):EffTermStep w H C h y p G u x:=by
  obtain ⟨i,iw,t,th,uit,body⟩:=step
  refine ⟨i,iw,t,th,uit,?_⟩
  rcases body with a|b|c|d|⟨k,km,nk,a,ah,s,sh,b,bh,c,ch,tas,sbc,v,vc,r,rc,z,zc,av,br,cz,op⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl d)))
  · obtain ⟨i₀,_,ii⟩:=ff.2.2 i (KPair_d.mem_l M uit tr (ff.input_mem_of_pairMember ur)).1
    obtain ⟨j₀,jα,tj⟩:=ff.2.2 t th
    obtain ⟨l,lα,al⟩:=ff.2.2 a ah
    obtain ⟨m,mα,sm⟩:=ff.2.2 s sh
    obtain ⟨n,nα,bn⟩:=ff.2.2 b bh
    obtain ⟨p₀,pα,cp⟩:=ff.2.2 c ch
    have jd:=(eff_term_pair_rank Z tr oα ff rank uit ii tj ur).2
    have ⟨lj,mj⟩:=eff_term_pair_rank Z tr oα ff rank tas al sm tj
    have ⟨nm,pm⟩:=eff_term_pair_rank Z tr oα ff rank sbc bn cp sm
    have od:=oα.mem (ff.output_mem_of_pairMember ur)
    have md:=od.transitive j₀ jd m mj
    exact .inr (.inr (.inr (.inr ⟨k,km,nk,a,ah,s,sh,b,bh,c,ch,tas,sbc,v,vc,r,rc,z,zc,
      (agree a l al (od.transitive j₀ jd l lj) v vc).mp av,
      (agree b n bn (od.transitive m md n nm) r rc).mp br,
      (agree c p₀ cp (od.transitive m md p₀ pm) z zc).mp cz,op⟩)))

include Z in
/-- Unfolding uniquely determines the term table using genuine rank
decrease of nested pair-coded subterms, not external well-foundedness. -/
theorem eff_term_unfold_unique {w H C h y p D G:M.Domain}
    (tr:M.TransitiveSet H)
    (d:∀u x,Rd_entry_d u x D↔M.mem u H∧M.mem x C∧EffTermStep w H C h y p D u x)
    (g:∀u x,Rd_entry_d u x G↔M.mem u H∧M.mem x C∧EffTermStep w H C h y p G u x):∀u x,Rd_entry_d u x D↔Rd_entry_d u x G:=by
  obtain ⟨α,f,oa,ff,_,rank⟩:=ZF.rk_image_l J Z tr
  obtainₛ B,bre:=⟪i∈α | ∃u∈H,rd_entry0_sat_l(u,i,f)∧EffTermDisagree(C,D,G,u)⟫
  have empty:∀i,¬M.mem i B:=by
    intro i ib
    obtain ⟨j,jb,min⟩:=KP.mem_minimal_exists_d K ⟨i,ib⟩
    obtain ⟨_,u,uh,uj,x,xc,dis⟩:=(bre j).mp jb
    have agree a k (ak:Rd_entry_d a k f)(kj:M.mem k j) v (vc:M.mem v C):
        Rd_entry_d a v D↔Rd_entry_d a v G:=by
      constructor
      · intro av
        apply Classical.byContradiction; intro no
        exact min k ((bre k).mpr ⟨ff.output_mem_of_pairMember ak,a,ff.input_mem_of_pairMember ak,ak,v,vc,.inl ⟨av,no⟩⟩) kj
      · intro av
        apply Classical.byContradiction; intro no
        exact min k ((bre k).mpr ⟨ff.output_mem_of_pairMember ak,a,ff.input_mem_of_pairMember ak,ak,v,vc,.inr ⟨av,no⟩⟩) kj
    rcases dis with ⟨yes,no⟩|⟨yes,no⟩
    · exact no ((g u x).mpr ⟨uh,xc,eff_term_step_lower Z tr oa ff rank uj agree ((d u x).mp yes).2.2⟩)
    · exact no ((d u x).mpr ⟨uh,xc,eff_term_step_lower Z tr oa ff rank uj
        (fun a k ak kj v vc=>(agree a k ak kj v vc).symm) ((g u x).mp yes).2.2⟩)
  have eq u x:Rd_entry_d u x D↔Rd_entry_d u x G:=by
    constructor
    · intro ux
      obtain ⟨uh,xc,_⟩:=(d u x).mp ux
      obtain ⟨i,iα,ui⟩:=ff.2.2 u uh
      apply Classical.byContradiction; intro no
      exact empty i ((bre i).mpr ⟨iα,u,uh,ui,x,xc,.inl ⟨ux,no⟩⟩)
    · intro ux
      obtain ⟨uh,xc,_⟩:=(g u x).mp ux
      obtain ⟨i,iα,ui⟩:=ff.2.2 u uh
      apply Classical.byContradiction; intro no
      exact empty i ((bre i).mpr ⟨iα,u,uh,ui,x,xc,.inr ⟨ux,no⟩⟩)
  exact eq

#print axioms eff_term_pair_rank
#print axioms eff_term_step_lower
#print axioms eff_term_unfold_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
