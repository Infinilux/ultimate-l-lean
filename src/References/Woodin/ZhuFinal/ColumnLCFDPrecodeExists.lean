import ColumnLCFDPrecode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem precode_canonical_exists {w R T Q J F : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (prod : M.IsCartesianProduct I Q T T)
    (inj : M.IsSetInjectionFromTo I J Q w)
    {z:M.Domain} (_ze:∀r,¬M.mem r z) (zw:M.mem z w)
    (cont : VpStrategicPrestrategy Z w R T F) :
    ∃c,LCPrecodeCanonical Z w R T Q J z c F := by
  obtainₛ (point) c,cf,cr := ⟪n∈w ↦ m∈w |
    VpFiniteLookup(w,R,T,Q,J,F,n,m)∨((∀a,¬VpFiniteLookup(w,R,T,Q,J,F,n,a))∧m=z)⟫ using I
  case value =>
    intro n nw
    by_cases ex : ∃m,VpFiniteLookup (M:=M) w R T Q J F n m
    · obtain ⟨m,lookup⟩ := ex
      refine ⟨m,vp_finite_lookup_bound Z cont lookup,.inl lookup,?_⟩
      intro m' hh
      exact hh.elim (fun h=>vp_finite_lookup_unique Z real space inj cont lookup h) (fun h=>(h.1 m lookup).elim)
    · refine ⟨z,zw,.inr ⟨fun a ah=>ex ⟨a,ah⟩,rfl⟩,?_⟩
      intro m hh
      exact hh.elim (fun h=>(ex ⟨m,h⟩).elim) (fun h=>h.2.symm)
  refine ⟨c,⟨(real.2 c).mpr cf,cont,?_⟩,?_⟩
  · intro y ν h ht yν m
    obtain ⟨V,ff,rows⟩ := cont.1
    have yr := ff.input_mem_of_pairMember yν
    have yf := (real.2 y).mp yr
    obtain ⟨k,kw,hf⟩ := (space h).mp ht
    constructor
    · intro hm
      obtain ⟨s,sf,rs,_⟩ := ds_prefix_l I Z real.1 yf kw
      have st := (space s).mpr ⟨k,kw,sf⟩
      have sy := (ds_restrict_iff_l I sf yf.1).mp rs
      have len := (vp_same_length Z sf hf ((real.1.isOrdinal K).transitive k kw) ((real.1.isOrdinal K).transitive k kw)).mpr rfl
      obtain ⟨p,psh⟩ := I.total s h
      have pq := (prod p).mpr ⟨s,st,h,ht,psh⟩
      obtain ⟨n,nw,pn⟩ := inj.1.2.2 p pq
      have lookup : VpFiniteLookup (M:=M) w R T Q J F n m := ⟨s,st,h,ht,p,pq,psh,pn,len,y,yr,ν,yν,sy,hm⟩
      exact ⟨s,st,p,pq,n,nw,psh,pn,len,sy,(cr n m).mpr ⟨nw,.inl lookup⟩⟩
    · rintro ⟨s,st,p,pq,n,nw,psh,pn,len,sy,nm⟩
      obtain ⟨m',_,hm'⟩ := (rows ν (ff.output_mem_of_pairMember yν)).2.2 h ht
      have lookup : VpFiniteLookup (M:=M) w R T Q J F n m' := ⟨s,st,h,ht,p,pq,psh,pn,len,y,yr,ν,yν,sy,hm'⟩
      have hnm := (cr n m).mp nm
      rcases hnm.2 with lex|bad
      · exact (vp_finite_lookup_unique Z real space inj cont lex lookup) ▸ hm'
      · exact (bad.1 m' lookup).elim
  · intro n nw m
    constructor
    · intro nm
      have hh:=(cr n m).mp nm
      refine ⟨cf.output_mem_of_pairMember nm,?_⟩
      rcases hh.2 with look|⟨nos,rfl⟩
      · exact .inl look
      · exact .inr ⟨nos,fun _=>Iff.rfl⟩
    · rintro ⟨mw,h⟩
      apply (cr n m).mpr
      refine ⟨nw,?_⟩
      rcases h with look|⟨nos,eq⟩
      · exact .inl look
      · exact .inr ⟨nos,Z.1.eq_of_same_members _ _ eq⟩
#print axioms precode_canonical_exists
end UltimateL.RouteCol.LCFD
