import UltimateL_WoodinSTKMSequence

/-! Recover the limit of a row and the compatibility of consecutive
limit rows. A sufficiently late single square controls both rows,
including their actual paired-real digits and ordinal labels. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q H D B X Y f α n m h s t a b c i j L P d e : M.Domain}

set_predicate GhKMAt / ghKMAt_m (L i j u) in M :=
  ⟪∃ n s d, rd_entry0_sat_l(n,s,L) ∧ rd_entry0_sat_l(i,d,s) ∧ rd_entry0_sat_l(j,u,d)⟫

set_predicate GhKMRow / ghKMRow_m (L i b) in M :=
  ⟪∀ j u, GhKMAt(L,i,j,u) → rd_entry0_sat_l(j,u,b)⟫

variable (seq : GhKMSequence Z w Q H B X Y f a P L)
    (edges : GhKMEdges Z w R Q B X Y f α)

include seq in
theorem gh_km_realization (ns : Rd_entry_d n s L) :
    ∃ x h, Fn0_d n B h ∧ GhKMHistory (M:=M) X Y h n x ∧ GhKMSquare (M:=M) Q h n s := by
  obtain ⟨m,_,sf,x,h,_,hf,hist,sq⟩ := seq.live n s ns
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K (seq.side n s ns)).2.1
    (fn0_function_l K sf).2.1
  exact ⟨x,h,hf,hist,sq⟩

include seq in
theorem gh_km_row_word (ns : Rd_entry_d n s L) (id' : Rd_entry_d i d s) : Fn0_d n Q d := by
  obtain ⟨_,_,hf,_,sq⟩ := gh_km_realization Z seq ns
  obtain ⟨b,_,ib⟩ := hf.2.1 i ((seq.side n s ns).bound_l id').1
  exact (sq i d b id' ib).1

include seq edges in
private theorem gh_km_at_unique {u v : M.Domain}
    (cu : GhKMAt (M:=M) L i j u) (cv : GhKMAt (M:=M) L i j v) : u=v := by
  obtain ⟨n,s,d,ns,id',ju⟩ := cu
  obtain ⟨m,t,e,mt,ie,jv⟩ := cv
  have df := fn0_function_l K (gh_km_row_word Z seq ns id')
  have ef := fn0_function_l K (gh_km_row_word Z seq mt ie)
  have ow := edges.omega.isOrdinal K
  rcases ow.compare_eq_l Z.1 (seq.seq.input_mem_of_pairMember ns)
      (seq.seq.input_mem_of_pairMember mt) with eq|lt|gt
  · subst m
    obtain rfl := seq.seq.1.2 n s t ns mt
    obtain rfl := (fn0_function_l K (seq.side n s ns)).1.2 i d e id' ie
    exact df.1.2 j u v ju jv
  · obtain ⟨p,q,r⟩ := ju
    exact ef.1.2 j u v ⟨p,q,seq.mono n m s t lt ns mt i d e id' ie p r⟩ jv
  obtain ⟨p,q,r⟩ := jv
  exact df.1.2 j u v ju ⟨p,q,seq.mono m n t s gt mt ns i e d ie id' p r⟩

include seq in
private theorem gh_km_prefix_near {v u : M.Domain} (ns : Rd_entry_d n s L)
    (id' : Rd_entry_d i d s) (du : M.MemberSubset d u)
    (bf : Fn0_d w Q b) (uf : Fn0_d w Q u) (row : GhKMRow (M:=M) L i b)
    (le : M.MemberSubset v n) : GhNear (M:=M) v b u := by
  intro j hj x
  obtain ⟨y,_,jy⟩ := (gh_km_row_word Z seq ns id').2.1 j (le j hj)
  have jby := row j y ⟨n,s,d,ns,id',jy⟩
  obtain ⟨p,hp,pd⟩ := jy
  have juy : Rd_entry_d j y u := ⟨p,hp,du p pd⟩
  exact ⟨fun jx => (fn0_function_l K bf).1.2 j y x jby jx ▸ juy,
    fun jx => (fn0_function_l K uf).1.2 j y x juy jx ▸ jby⟩

include seq edges in
theorem gh_km_limit_row (iw : M.mem i w) :
    ∃ b, M.mem b B ∧ GhKMRow (M:=M) L i b := by
  obtainₛ (point) b,fn,read := ⟪j ∈ w ↦ u ∈ Q | GhKMAt(L,i,j,u)⟫ using J
  case value =>
    intro j jw
    obtain ⟨n,nw,hi,hj⟩ := gh_later Z edges.omega iw jw
    obtain ⟨s,_,ns⟩ := seq.seq.2.2 n nw
    obtain ⟨d,_,id'⟩ := (seq.side n s ns).2.1 i hi
    obtain ⟨u,uq,ju⟩ := (gh_km_row_word Z seq ns id').2.1 j hj
    have hit : GhKMAt (M:=M) L i j u := ⟨n,s,d,ns,id',ju⟩
    exact ⟨u,uq,hit,fun _ h => gh_km_at_unique Z seq edges hit h⟩
  have row : GhKMRow (M:=M) L i b := by
    rintro j u ⟨n,s,d,ns,id',ju⟩
    have jn := ((gh_km_row_word Z seq ns id').bound_l ju).1
    exact (read j u).mpr ⟨edges.omega.transitive K n (seq.seq.input_mem_of_pairMember ns) j jn,
      n,s,d,ns,id',ju⟩
  refine ⟨b,edges.closed b (fn0_of_function_l K fn) ?_,row⟩
  intro k kw
  obtain ⟨n,nw,hi,hk⟩ := gh_later Z edges.omega iw kw
  obtain ⟨s,_,ns⟩ := seq.seq.2.2 n nw
  obtain ⟨d,_,id'⟩ := (seq.side n s ns).2.1 i hi
  obtain ⟨_,_,hf,_,sq⟩ := gh_km_realization Z seq ns
  obtain ⟨u,hb,iu⟩ := hf.2.1 i hi
  exact ⟨u,hb,gh_km_prefix_near Z seq ns id' (sq i d u id' iu).2
    (fn0_of_function_l K fn) (edges.letters u hb) row
    (((edges.omega.isOrdinal K).mem nw).transitive.memberSubset hk)⟩

include seq edges in
theorem gh_km_limit_glue (ij : M.SuccessorOf j i) (jw : M.mem j w)
    (hb : M.mem b B) (hc : M.mem c B)
    (ib : GhKMRow (M:=M) L i b) (jc : GhKMRow (M:=M) L j c) : GhKMMeet (M:=M) X Y b c := by
  apply edges.glue b c hb hc
  intro k kw
  obtain ⟨n,nw,hj,hk⟩ := gh_later Z edges.omega jw kw
  have on' := (edges.omega.isOrdinal K).mem nw
  have hi := on'.transitive j hj i ij.predecessor_mem
  obtain ⟨s,_,ns⟩ := seq.seq.2.2 n nw
  obtain ⟨d,_,id'⟩ := (seq.side n s ns).2.1 i hi
  obtain ⟨e,_,je⟩ := (seq.side n s ns).2.1 j hj
  obtain ⟨_,_,hf,hist,sq⟩ := gh_km_realization Z seq ns
  obtain ⟨u,hu,iu⟩ := hf.2.1 i hi
  obtain ⟨v,hv,jv⟩ := hf.2.1 j hj
  exact ⟨u,v,hu,hv,
    gh_km_prefix_near Z seq ns id' (sq i d u id' iu).2 (edges.letters b hb)
      (edges.letters u hu) ib (on'.transitive.memberSubset hk),
    gh_km_prefix_near Z seq ns je (sq j e v je jv).2 (edges.letters c hc)
      (edges.letters v hv) jc (on'.transitive.memberSubset hk),hist.1 i j u v ij iu jv⟩

#print axioms gh_km_realization
#print axioms gh_km_row_word
#print axioms gh_km_limit_row
#print axioms gh_km_limit_glue
end UltimateL.Intro.RankMarker
