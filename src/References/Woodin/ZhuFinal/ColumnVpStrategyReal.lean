import ColumnVpHODInaccessible
import YesMetaZFC.SetTheory.Card.CountablePair
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpSameLength / vpSameLength_m (w s h) in M :=
  ⟪∀i∈w,(∃a∈w,rd_entry0_sat_l(i,a,s))↔(∃a∈w,rd_entry0_sat_l(i,a,h))⟫

theorem vp_same_length {w s h a b : M.Domain}
    (sa : M.IsSetFunctionFromTo I s a w) (hb : M.IsSetFunctionFromTo I h b w)
    (aw : M.MemberSubset a w) (bw : M.MemberSubset b w) :
    VpSameLength (M:=M) w s h ↔ a=b := by
  constructor
  · intro eq
    apply Z.1.eq_of_same_members
    intro i
    constructor
    · intro ia
      obtain ⟨m,mw,im⟩ := sa.2.2 i ia
      obtain ⟨n,nw,inn⟩ := (eq i (aw i ia)).mp ⟨m,mw,im⟩
      exact hb.input_mem_of_pairMember inn
    · intro ib
      obtain ⟨m,mw,im⟩ := hb.2.2 i ib
      obtain ⟨n,nw,inn⟩ := (eq i (bw i ib)).mpr ⟨m,mw,im⟩
      exact sa.input_mem_of_pairMember inn
  · intro eq i iw
    subst b
    constructor
    · rintro ⟨m,mw,im⟩
      obtain ⟨n,nw,inn⟩ := hb.2.2 i (sa.input_mem_of_pairMember im)
      exact ⟨n,nw,inn⟩
    · rintro ⟨m,mw,im⟩
      obtain ⟨n,nw,inn⟩ := sa.2.2 i (hb.input_mem_of_pairMember im)
      exact ⟨n,nw,inn⟩

set_predicate VpFiniteLookup / vpFiniteLookup_m (w R T Q J F n m) in M :=
  ⟪∃s∈T,∃h∈T,∃p∈Q,kpair0_sat_l(p,s,h)∧rd_entry0_sat_l(p,n,J)∧VpSameLength(w,s,h)∧
    ∃y∈R,∃ν,rd_entry0_sat_l(y,ν,F)∧s⊆y∧rd_entry0_sat_l(h,m,ν)⟫

set_predicate VpFiniteRead / vpFiniteRead_m (w T Q J c y h m) in M :=
  ⟪∃s∈T,∃p∈Q,∃n∈w,kpair0_sat_l(p,s,h)∧rd_entry0_sat_l(p,n,J)∧VpSameLength(w,s,h)∧s⊆y∧
    rd_entry0_sat_l(n,m,c)⟫

theorem vp_finite_lookup_unique {w R T Q J F n m m' : M.Domain} 
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (inj : M.IsSetInjectionFromTo I J Q w) (cont : VpStrategicPrestrategy Z w R T F)
    (left : VpFiniteLookup (M:=M) w R T Q J F n m)
    (right : VpFiniteLookup (M:=M) w R T Q J F n m') : m=m' := by
  obtain ⟨s,st,h,ht,p,pq,psh,pn,len,y,yr,ν,yν,sy,hm⟩ := left
  obtain ⟨s',s't,h',h't,p',p'q,p'sh',p'n,len',y',y'r,ν',y'ν',s'y',hm'⟩ := right
  obtain rfl := inj.2 p p' n pn p'n
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M psh p'sh'
  obtain ⟨k,kw,hf⟩ := (space h).mp ht
  obtain ⟨a,aw,sf⟩ := (space s).mp st
  have wo := real.1.isOrdinal K
  obtain rfl := (vp_same_length Z sf hf (wo.transitive a aw) (wo.transitive k kw)).mp len
  have pref : TrackPrefixAgree (M:=M) a y y' := by
    intro i ik b b' ib ib'
    obtain ⟨v,vw,iv⟩ := sf.2.2 i ik
    have yl : Rd_entry_d i v y := by
      obtain ⟨t,tp,ts⟩ := iv
      exact ⟨t,tp,sy t ts⟩
    have yr' : Rd_entry_d i v y' := by
      obtain ⟨t,tp,ts⟩ := iv
      exact ⟨t,tp,s'y' t ts⟩
    have eq : b=b' := (((real.2 y).mp yr).1.2 i b v ib yl).trans (((real.2 y').mp y'r).1.2 i b' v ib' yr').symm
    exact fun _=>eq ▸ Iff.rfl
  exact Z.1.eq_of_same_members _ _ (cont.2 y y' ν ν' h a m m' yν y'ν' kw hf pref hm hm')

theorem vp_finite_lookup_bound {w R T Q J F n m : M.Domain}
    (cont : VpStrategicPrestrategy Z w R T F) (left : VpFiniteLookup (M:=M) w R T Q J F n m) : M.mem m w := by
  obtain ⟨_,_,h,_,_,_,_,_,_,y,yr,ν,yν,_,hm⟩ := left
  obtain ⟨V,ff,rows⟩ := cont.1
  exact (rows ν (ff.output_mem_of_pairMember yν)).output_mem_of_pairMember hm

/-- A prefix-continuous strategic move over the literal Baire carrier
has one genuine real code. No transversal of degree classes is chosen. -/
theorem vp_finite_prestrategy_real_code {w R T Q J F : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (prod : M.IsCartesianProduct I Q T T)
    (inj : M.IsSetInjectionFromTo I J Q w)
    (cont : VpStrategicPrestrategy Z w R T F) :
    ∃c,M.mem c R∧∀y ν h m,Rd_entry_d y ν F→M.mem h T→
      (Rd_entry_d h m ν↔VpFiniteRead (M:=M) w T Q J c y h m) := by
  obtain ⟨z,ze,zw⟩ := real.1.1.1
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
  refine ⟨c,(real.2 c).mpr cf,?_⟩
  intro y ν h m yν ht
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

#print axioms vp_finite_prestrategy_real_code
end UltimateL.RouteCol

