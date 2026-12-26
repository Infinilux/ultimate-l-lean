import ColumnZhuBadPackExcludes
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_bad_space_unique {w Q C P G H A Y P' G' H' A' Y':M.Domain}
    (a:ZhuBadLetterSpace Z w Q C P G H A Y)(b:ZhuBadLetterSpace Z w Q C P' G' H' A' Y'):
    P=P'∧G=G'∧H=H'∧A=A'∧Y=Y':=by
  have eq {X X' u v:M.Domain}(h:M.IsCartesianProduct J X u v)(k:M.IsCartesianProduct J X' u v):X=X':=
    Z.1.eq_of_same_members X X' fun t=>(h t).trans (k t).symm
  obtain rfl:=eq a.payload b.payload
  obtain rfl:=eq a.gm b.gm
  obtain rfl:=eq a.fgm b.fgm
  obtain rfl:=eq a.alphabetAux b.alphabetAux
  obtain rfl:=eq a.alphabet b.alphabet
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

include Z in
theorem zhu_bad_maps_unique {w Q C P G H A Y l r f g m l' r' f' g' m':M.Domain}
    (a:ZhuBadLetterFrame Z w Q C P G H A Y l r f g m)
    (b:ZhuBadLetterFrame Z w Q C P G H A Y l' r' f' g' m'):
    l=l'∧r=r'∧f=f'∧g=g'∧m=m':=by
  have vals {v u t i j k:M.Domain}(vy:M.mem v Y)(read:ZhuBadLetterRead v u t i j k):
      Rd_entry_d v u l∧Rd_entry_d v t r∧Rd_entry_d v i f∧Rd_entry_d v j g∧Rd_entry_d v k m:=
    (a.read v u t i j k vy).mpr read
  have vals' {v u t i j k:M.Domain}(vy:M.mem v Y)(read:ZhuBadLetterRead v u t i j k):
      Rd_entry_d v u l'∧Rd_entry_d v t r'∧Rd_entry_d v i f'∧Rd_entry_d v j g'∧Rd_entry_d v k m':=
    (b.read v u t i j k vy).mpr read
  have eq {F F' B:M.Domain}(hf:M.IsSetFunctionFromTo J F Y B)(hg:M.IsSetFunctionFromTo J F' Y B)
      (shared:∀v,M.mem v Y→∃x,Rd_entry_d v x F∧Rd_entry_d v x F'):F=F':=by
    apply hf.1.1.eq_of_pairMember_iff Z.1 hg.1.1
    intro v x
    constructor
    · intro vx
      obtain ⟨u,vu,vu'⟩:=shared v (hf.input_mem_of_pairMember vx)
      exact hf.1.2 v u x vu vx▸vu'
    · intro vx
      obtain ⟨u,vu,vu'⟩:=shared v (hg.input_mem_of_pairMember vx)
      exact hg.1.2 v u x vu' vx▸vu
  refine ⟨eq a.lFn b.lFn ?_,eq a.rFn b.rFn ?_,eq a.fFn b.fFn ?_,eq a.gFn b.gFn ?_,eq a.mFn b.mFn ?_⟩
  all_goals
    intro v vy
    obtain ⟨u,t,i,j,k,_,_,_,_,_,read⟩:=zhu_bad_letter_total Z a.space vy
  · exact ⟨u,(vals vy read).1,(vals' vy read).1⟩
  · exact ⟨t,(vals vy read).2.1,(vals' vy read).2.1⟩
  · exact ⟨i,(vals vy read).2.2.1,(vals' vy read).2.2.1⟩
  · exact ⟨j,(vals vy read).2.2.2.1,(vals' vy read).2.2.2.1⟩
  · exact ⟨k,(vals vy read).2.2.2.2,(vals' vy read).2.2.2.2⟩

#print axioms zhu_bad_space_unique
#print axioms zhu_bad_maps_unique
end UltimateL.RouteCol
