import UltimateL_WoodinGHNameComposition
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

set_predicate ZhuRpLeft / zhuRpLeft_m (w NP t a) in M using J,Z.1 :=
  ⟪fn0_sat_l(w,w,a)∧∃b,fn0_sat_l(w,w,b)∧Rp_d(NP,a,b,t)⟫
set_predicate ZhuRpRight / zhuRpRight_m (w NP t b) in M using J,Z.1 :=
  ⟪fn0_sat_l(w,w,b)∧∃a,fn0_sat_l(w,w,a)∧Rp_d(NP,a,b,t)⟫

include Z in
theorem zhu_rp_projection_names {w R NP:M.Domain}
    (real:Baire_d J w R)(np:Npair_d J w NP)(nop:Od_d NP):
    ∃l r:M.Domain→M.Domain,GhRealName (M:=M) w l∧GhRealName (M:=M) w r∧
      ∀t,Fn0_d w w t→Rp_d J NP (l t) (r t) t:=by
  let ρ:Env M 2:=⟨fun i=>[w,NP].get i,fun _=>w⟩
  have od:∀i,Od_d (ρ.bound i):=Fin.cases (od_ordinal_l Z (real.1.isOrdinal K)) (fun i=>Fin.cases nop (fun j=>j.elim0) i)
  let left:BinarySchema 2:=⟨closedₛ zhuRpLeft_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let right:BinarySchema 2:=⟨closedₛ zhuRpRight_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  have lread t a:left.denote ρ t a↔ZhuRpLeft Z w NP t a:=by
    simp only [left,schema_eval,zhuRpLeft_sat_l Z];rfl
  have rread t a:right.denote ρ t a↔ZhuRpRight Z w NP t a:=by
    simp only [right,schema_eval,zhuRpRight_sat_l Z];rfl
  obtain ⟨l,lr,la⟩:=gh_reading_make Z real left ρ od lread (by
    intro t tf
    obtain ⟨a,b,af,bf,pair⟩:=rp_decode_l J Z np (fn0_function_l K tf)
    refine ⟨a,⟨fn0_of_function_l K af,b,fn0_of_function_l K bf,pair⟩,?_⟩
    rintro a' ⟨af',b',bf',pair'⟩
    exact (rp_injective_l J Z.1 np af bf (fn0_function_l K af') (fn0_function_l K bf') pair pair').1)
  obtain ⟨r,rr,ra⟩:=gh_reading_make Z real right ρ od rread (by
    intro t tf
    obtain ⟨a,b,af,bf,pair⟩:=rp_decode_l J Z np (fn0_function_l K tf)
    refine ⟨b,⟨fn0_of_function_l K bf,a,fn0_of_function_l K af,pair⟩,?_⟩
    rintro b' ⟨bf',a',af',pair'⟩
    exact (rp_injective_l J Z.1 np af bf (fn0_function_l K af') (fn0_function_l K bf') pair pair').2)
  have pair t (tf:Fn0_d w w t):Rp_d J NP (l t) (r t) t:=by
    obtain ⟨lf,b,bf,pair⟩:=la t tf
    obtain ⟨rf,a,af,pair'⟩:=ra t tf
    have eq: b=r t:=(rp_injective_l J Z.1 np (fn0_function_l K lf) (fn0_function_l K bf)
      (fn0_function_l K af) (fn0_function_l K rf) pair pair').2
    exact eq▸pair
  have same {t s n:M.Domain}(tf:Fn0_d w w t)(sf:Fn0_d w w s)(near:GhNear n t s):
      GhNear n (l t) (l s)∧GhNear n (r t) (r s):=by
    have digit i (in':M.mem i n) a b
        (al:Rd_entry_d i a (l t))(br:Rd_entry_d i b (r t)):
        Rd_entry_d i a (l s)∧Rd_entry_d i b (r s):=by
      obtain ⟨v,vw,nv⟩:=np_total_l J np ((la t tf).1.bound_l al).2 ((ra t tf).1.bound_l br).2
      have it:Rd_entry_d i v t:=((pair t tf).2 i v).mpr ⟨a,b,al,br,nv⟩
      obtain ⟨a',b',al',br',nv'⟩:=((pair s sf).2 i v).mp ((near i in' v).mp it)
      obtain ⟨rfl,rfl⟩:=np_injective_l J np nv nv'
      exact ⟨al',br'⟩
    have digit' i (in':M.mem i n) a b
        (al:Rd_entry_d i a (l s))(br:Rd_entry_d i b (r s)):
        Rd_entry_d i a (l t)∧Rd_entry_d i b (r t):=by
      obtain ⟨v,vw,nv⟩:=np_total_l J np ((la s sf).1.bound_l al).2 ((ra s sf).1.bound_l br).2
      have it:Rd_entry_d i v s:=((pair s sf).2 i v).mpr ⟨a,b,al,br,nv⟩
      obtain ⟨a',b',al',br',nv'⟩:=((pair t tf).2 i v).mp ((near i in' v).mpr it)
      obtain ⟨rfl,rfl⟩:=np_injective_l J np nv nv'
      exact ⟨al',br'⟩
    refine ⟨fun i in' a=>⟨fun al=>?_,fun al=>?_⟩,fun i in' b=>⟨fun br=>?_,fun br=>?_⟩⟩
    · obtain ⟨b,_,br⟩:=(ra t tf).1.2.1 i ((la t tf).1.bound_l al).1
      exact (digit i in' a b al br).1
    · obtain ⟨b,_,br⟩:=(ra s sf).1.2.1 i ((la s sf).1.bound_l al).1
      exact (digit' i in' a b al br).1
    · obtain ⟨a,_,al⟩:=(la t tf).1.2.1 i ((ra t tf).1.bound_l br).1
      exact (digit i in' a b al br).2
    · obtain ⟨a,_,al⟩:=(la s sf).1.2.1 i ((ra s sf).1.bound_l br).1
      exact (digit' i in' a b al br).2
  have stable (f:M.Domain→M.Domain)(fn:∀t,Fn0_d w w t→Fn0_d w w (f t))
      (guard:∀t s n,Fn0_d w w t→Fn0_d w w s→GhNear n t s→GhNear n (f t) (f s)):
      GhStable w f:=by
    intro t tf a
    by_cases hit:∃i v,M.mem i w∧KPair_d M a i v
    · obtain ⟨i,v,iw,ap⟩:=hit
      obtain ⟨n,s,nw⟩:=real.1.1.2 i iw
      have mem z:M.mem a z↔Rd_entry_d i v z:=⟨fun h=>⟨a,ap,h⟩,fun ⟨b,bp,bz⟩=>kpair_unique_l M Z.1 bp ap▸bz⟩
      exact ⟨n,nw,fun y yf nr=>(mem (f t)).trans ((guard t y n tf yf nr i s.predecessor_mem v).trans (mem (f y)).symm)⟩
    · obtain ⟨o,_,ow⟩:=real.1.1.1
      have miss z (zf:Fn0_d w w z)(h:M.mem a (f z)):False:=by
        obtain ⟨i,iw,v,_,ap⟩:=(fn z zf).1 a h
        exact hit ⟨i,v,iw,ap⟩
      exact ⟨o,ow,fun z zf _=>iff_of_false (miss t tf) (miss z zf)⟩
  exact ⟨l,r,⟨lr,stable l (fun t tf=>(la t tf).1) (fun t s n tf sf nr=>(same tf sf nr).1),fun t tf=>(la t tf).1⟩,
    ⟨rr,stable r (fun t tf=>(ra t tf).1) (fun t s n tf sf nr=>(same tf sf nr).2),fun t tf=>(ra t tf).1⟩,pair⟩

#print axioms zhu_rp_projection_names
end UltimateL.RouteCol
