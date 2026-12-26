import AvgTreeLexStep

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate AvgLexBranch / avgLexBranch_m (w Q F T j b) in M using J,Z.1 :=
  ⟪(Formula.satisfies_isFunctionFromTo_iff(b,w,Q)∧Branch_d(F,T,b))∧
    (∀n∈w,∀u α,rd_entry0_sat_l(n,u,b)→rd_entry0_sat_l(u,α,j)→
       ∀p,(Formula.satisfies_isFunctionFromTo_iff(p,w,Q)∧Branch_d(F,T,p))→
         (∀k∈n,∀x,rd_entry0_sat_l(k,x,b)→rd_entry0_sat_l(k,x,p))→
         ∀v β,rd_entry0_sat_l(n,v,p)→rd_entry0_sat_l(v,β,j)→¬β∈α)⟫

/-- Genuine least whole branch, not the potentially nonexistent
    lexicographically least real of a projected set. -/
theorem avg_lex_branch_exists {w Ω Q F T j:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Ω)(inj:M.IsSetInjectionFromTo J j Q Ω)
    (fs:Fseq_space_d J w Q F)
    (hit:∃b,M.IsSetFunctionFromTo J b w Q∧Branch_d F T b):
    ∃b,AvgLexBranch Z w Q F T j b:=by
  obtain ⟨b₀,b₀f,b₀t⟩:=hit
  obtain ⟨S,N,kernel,nf,read⟩:=avg_lex_successor Z hw ord inj (T:=T) fs
  obtain ⟨z,ze,zw⟩:=hw.1.1
  have zs:=(kernel z).mpr ⟨(fs z).mpr ⟨z,zw,ds_empty_fun_l J ze⟩,
    b₀,b₀f,b₀t,fun x xz=>(ze x xz).elim⟩
  obtain ⟨H,hf,zero,steps⟩:=ZFC.iterate_l J Z hw nf zs
  have step {s t} (st:Rd_entry_d s t N):Step_d J w s t:=by
    obtain ⟨_,α,_,⟨_,u,e,ua⟩,_⟩:=(read s t).mp st
    exact ⟨u,e⟩
  obtain ⟨b,bf,pathAt⟩:=ds_path_run_l J Z hw
    (fun s ss=>(fs s).mp ((kernel s).mp ss).1) hf ze zero
    (fun n m s t succ ns mt=>step (steps n m s t succ ns mt))
  have bt:Branch_d F T b:=by
    apply (tree_branch_l J Z hw fs bf).mpr
    intro n nw
    obtain ⟨s,ss,ns⟩:=hf.2.2 n nw
    obtain ⟨sF,p,pf,pt,sp⟩:=(kernel s).mp ss
    exact ⟨s,pt s sF sp,(ds_restrict_iff_l J (pathAt n s ns).1 bf.1).mpr (pathAt n s ns).2⟩
  refine ⟨b,⟨bf,bt⟩,?_⟩
  intro n nw u α nu ua p fp same v β nv vb
  obtain ⟨m,sm,mw⟩:=hw.1.2 n nw
  obtain ⟨s,_,ns⟩:=hf.2.2 n nw
  obtain ⟨t,_,mt⟩:=hf.2.2 m mw
  obtain ⟨sf,sb⟩:=pathAt n s ns
  obtain ⟨_,tb⟩:=pathAt m t mt
  obtain ⟨_,γ,_,⟨_,u',e,u'g⟩,least⟩:=(read s t).mp (steps n m s t sm ns mt)
  have nu':Rd_entry_d n u' t:=(Fseq_end_d.entries_l J Z.1 e sf.2.1 n u').mpr (.inr ⟨rfl,rfl⟩)
  obtain rfl:u'=u:=bf.1.2 n u' u (nu'.elim (fun x hx=>⟨x,hx.1,tb x hx.2⟩)) nu
  obtain rfl:γ=α:=inj.1.1.2 _ γ α u'g ua
  have sp:M.MemberSubset s p:=by
    intro x xs
    obtain ⟨k,d,kd⟩:=sf.1.1 x xs
    obtain ⟨y,ky,yp⟩:=same k (sf.input_mem_of_pairMember ⟨x,kd,xs⟩) d ⟨x,kd,sb x xs⟩
    exact kpair_unique_l M Z.1 ky kd ▸ yp
  obtain ⟨m',t',mw',tf',tp',te'⟩:=avg_lex_prefix_step Z hw nw fp.1 sf sp nv
  have ts':=(kernel t').mpr ⟨(fs t').mpr ⟨m',mw',tf'⟩,p,fp.1,fp.2,tp'⟩
  exact fun ba=>least β ba ⟨t',ts',ts',v,te',vb⟩

theorem avg_lex_branch_unique {w Ω Q F T j b d:M.Domain}
    (hw:M.IsOmega w)(ord:M.IsOrdinal Ω)(inj:M.IsSetInjectionFromTo J j Q Ω)
    (B:AvgLexBranch Z w Q F T j b)(D:AvgLexBranch Z w Q F T j d):b=d:=by
  obtainₛ A,read:=⟪n∈w | ∃u v,rd_entry0_sat_l(n,u,b)∧rd_entry0_sat_l(n,v,d)∧¬(u=v)⟫ using J
  have bf:=B.1.1
  have df:=D.1.1
  have none:∀n,¬M.mem n A:=by
    intro n na
    obtain ⟨k,ka,min⟩:=KP.mem_minimal_exists_d K ⟨n,na⟩
    obtain ⟨kw,u,v,ku,kv,neq⟩:=(read k).mp ka
    obtain ⟨α,αΩ,ua⟩:=inj.1.2.2 u (bf.output_mem_of_pairMember ku)
    obtain ⟨β,βΩ,vb⟩:=inj.1.2.2 v (df.output_mem_of_pairMember kv)
    have same {l x} (lk:M.mem l k)(lx:Rd_entry_d l x b):Rd_entry_d l x d:=by
      have lw:=(hw.isOrdinal K).transitive k kw l lk
      obtain ⟨x',_,lx'⟩:=df.2.2 l lw
      have eq:x=x':=Classical.byContradiction
        (fun ne=>min l ((read l).mpr ⟨lw,x,x',lx,lx',ne⟩) lk)
      exact eq.symm▸lx'
    have same' {l x} (lk:M.mem l k)(lx:Rd_entry_d l x d):Rd_entry_d l x b:=by
      have lw:=(hw.isOrdinal K).transitive k kw l lk
      obtain ⟨x',_,lx'⟩:=bf.2.2 l lw
      have eq:x'=x:=Classical.byContradiction
        (fun ne=>min l ((read l).mpr ⟨lw,x',x,lx',lx,ne⟩) lk)
      exact eq▸lx'
    rcases ord.compare_eq_l Z.1 αΩ βΩ with rfl|ab|ba
    · exact neq (inj.2 u v α ua vb)
    · exact D.2 k kw v β kv vb b B.1 (fun _ lk _ edge=>same' lk edge) u α ku ua ab
    · exact B.2 k kw u α ku ua d D.1 (fun _ lk _ edge=>same lk edge) v β kv vb ba
  refine bf.1.1.eq_of_pairMember_iff Z.1 df.1.1 (fun n u=>⟨?_,?_⟩)
  · intro nu
    have nw:=bf.input_mem_of_pairMember nu
    obtain ⟨v,_,nv⟩:=df.2.2 n nw
    have eq:u=v:=Classical.byContradiction
      (fun ne=>none n ((read n).mpr ⟨nw,u,v,nu,nv,ne⟩))
    exact eq.symm▸nv
  · intro nu
    have nw:=df.input_mem_of_pairMember nu
    obtain ⟨v,_,nv⟩:=bf.2.2 n nw
    have eq:v=u:=Classical.byContradiction
      (fun ne=>none n ((read n).mpr ⟨nw,v,u,nv,nu,ne⟩))
    exact eq▸nv

#print axioms avg_lex_branch_exists
#print axioms avg_lex_branch_unique
end UltimateL.RouteCol.AvgTree
