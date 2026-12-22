import UltimateL_WoodinHCPackedAnchor
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! Deterministic choice of the next support letter of a packed
chart atom. Extendibility means existence of an actual full branch
over the fixed chart real, not membership in an arbitrarily tall tree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhChartBranch / ghChartBranch_m (w Q F T c b) in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(b,w,Q) ∧ Branch_d(F,T,b) ∧
    Formula.satisfies_isLeftFunctionProjection_iff(c,b,w,w)⟫

set_predicate GhChartNextCandidate / ghChartNextCandidate_m (w S s t α) in M using I, Z.1 :=
  ⟪t ∈ S ∧ ∃ a u, fseq_end_sat_l(w,t,s,u) ∧ kpair0_sat_l(u,a,α)⟫

set_predicate GhChartMinStep / ghChartMinStep_m (w η S s t) in M using I, Z.1 :=
  ⟪∃ α ∈ η, (t ∈ S ∧ ∃ a u, fseq_end_sat_l(w,t,s,u) ∧ kpair0_sat_l(u,a,α)) ∧
    (∀ β ∈ α, ¬ ∃ v ∈ S, v ∈ S ∧ ∃ a u, fseq_end_sat_l(w,v,s,u) ∧ kpair0_sat_l(u,a,β))⟫

set_predicate GhChartExtendKernel / ghChartExtendKernel_m (w Q F T c S) in M using I, Z.1 :=
  ⟪∀ s, s ∈ S ↔ s ∈ F ∧ ∃ b, (Formula.satisfies_isFunctionFromTo_iff(b,w,Q) ∧ Branch_d(F,T,b) ∧ Formula.satisfies_isLeftFunctionProjection_iff(c,b,w,w)) ∧ s ⊆ b⟫

/-- The successor prefix of a genuine branch is still extendible by
that literal branch. No use of DC or host finiteness. -/
private theorem gh_chart_prefix_step {w Q b s n u : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (bf : M.IsSetFunctionFromTo I b w Q)
    (sf : M.IsSetFunctionFromTo I s n Q) (sb : M.MemberSubset s b)
    (nu : Rd_entry_d n u b) :
    ∃ m t, M.mem m w ∧ M.IsSetFunctionFromTo I t m Q ∧ M.MemberSubset t b ∧
      Fseq_end_d I w t s u := by
  obtain ⟨m,step,mw⟩ := hw.1.2 n nw
  obtain ⟨t,tf,ct,_⟩ := ds_prefix_l I Z hw bf mw
  have cs := (ds_restrict_iff_l I sf bf.1).mpr sb
  have sub := ds_prefix_mono_l I sf tf.1 cs ct (fun k kn => (step k).mpr (.inl kn))
  have rs := (ds_restrict_iff_l I sf tf.1).mpr sub
  have last := (ct.2 n u).mpr ⟨step.predecessor_mem,nu⟩
  let o := hw.isOrdinal K
  exact ⟨m,t,mw,tf,(ds_restrict_iff_l I tf bf.1).mp ct,m,n,
    ⟨⟨mw,⟨o.mem mw,tf.1,tf.2.1⟩⟩,nw,step,⟨nw,⟨o.mem nw,sf.1,sf.2.1⟩⟩,rs,last⟩⟩

/-- A fixed-chart branch determines the first digit of each candidate
at the same next position. Thus two candidates with the same support
label are the very same node. -/
private theorem gh_chart_next_unique {w Q F T c S s t v α : M.Domain}
    (kernel : GhChartExtendKernel Z w Q F T c S)
    (ht : GhChartNextCandidate Z w S s t α)
    (hv : GhChartNextCandidate Z w S s v α) : t = v := by
  obtain ⟨tt,a,u,te,ua⟩ := ht
  obtain ⟨vt,a',u',ve,va⟩ := hv
  obtain ⟨_,b,⟨_,_,bLeft⟩,tb⟩ := (kernel t).mp tt
  obtain ⟨_,b',⟨_,_,bLeft'⟩,vb⟩ := (kernel v).mp vt
  have sameLetter : u = u' := by
    obtain ⟨m,n,dt⟩ := te
    obtain ⟨m',n',dv⟩ := ve
    have en : n' = n := dv.prefix_sequence.2.2.2.eq Z.1 dt.prefix_sequence.2.2.2
    subst n'
    have na := (bLeft.2 n a).mpr ⟨u,α,dt.last_value.elim (fun p hp => ⟨p,hp.1,tb p hp.2⟩),ua⟩
    have nb := (bLeft'.2 n a').mpr ⟨u',α,dv.last_value.elim (fun p hp => ⟨p,hp.1,vb p hp.2⟩),va⟩
    obtain rfl : a' = a := bLeft.1.1.2 n a' a nb na
    exact kpair_unique_l M Z.1 ua va
  exact fseq_end_rebuild_l I Z.1 te (sameLetter.symm ▸ ve)

/-- The extendible kernel of the actual fixed-chart row tree carries
an actual deterministic successor graph, minimizing the ordinal
component. Its successful apply read is first-order, so it can later
be assembled uniformly across row pairs. -/
theorem gh_chart_extendible_successor {w η Q F T c : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η)
    (prod : M.IsCartesianProduct I Q w η) (fs : Fseq_space_d I w Q F) :
    ∃ S N, GhChartExtendKernel Z w Q F T c S ∧ M.IsSetFunctionFromTo I N S S ∧
      ∀ s t, Rd_entry_d s t N ↔ M.mem s S ∧ GhChartMinStep Z w η S s t := by
  obtainₛ S, kernel := ⟪s ∈ F | ∃ b, (Formula.satisfies_isFunctionFromTo_iff(b,w,Q) ∧ Branch_d(F,T,b) ∧ Formula.satisfies_isLeftFunctionProjection_iff(c,b,w,w)) ∧ s ⊆ b⟫ using I
  have read : GhChartExtendKernel Z w Q F T c S := kernel
  have cand (s : M.Domain) (ss : M.mem s S) :
      ∃ α, M.mem α η ∧ ∃ t, M.mem t S ∧ GhChartNextCandidate Z w S s t α := by
    obtain ⟨sF,b,full,sb⟩ := (kernel s).mp ss
    obtain ⟨n,nw,sf⟩ := (fs s).mp sF
    obtain ⟨u,uq,nu⟩ := full.1.2.2 n nw
    obtain ⟨a,_,α,aη,kp⟩ := (prod u).mp uq
    obtain ⟨m,t,mw,tf,tb,e⟩ := gh_chart_prefix_step Z hw nw full.1 sf sb nu
    have ts := (kernel t).mpr ⟨(fs t).mpr ⟨m,mw,tf⟩,b,full,tb⟩
    exact ⟨α,aη,t,ts,ts,a,u,e,kp⟩
  have minimal (s : M.Domain) (ss : M.mem s S) :
      ∃ t, M.mem t S ∧ GhChartMinStep Z w η S s t := by
    obtainₛ D, dRead := ⟪α ∈ η | ∃ t ∈ S, (t ∈ S ∧ ∃ a u, fseq_end_sat_l(w,t,s,u) ∧ kpair0_sat_l(u,a,α))⟫ using I
    obtain ⟨a,aη,aC⟩ := cand s ss
    obtain ⟨α,αD,least⟩ := KP.mem_minimal_exists_d K ⟨a,(dRead a).mpr ⟨aη,aC⟩⟩
    obtain ⟨αη,t,ts,tc⟩ := (dRead α).mp αD
    exact ⟨t,ts,α,αη,tc,fun β βα bad =>
      least β ((dRead β).mpr ⟨oη.transitive α αη β βα,bad⟩) βα⟩
  obtainₛ (point) N, nf, law := ⟪s ∈ S ↦ t ∈ S |
    ∃ α ∈ η, (t ∈ S ∧ ∃ a u, fseq_end_sat_l(w,t,s,u) ∧ kpair0_sat_l(u,a,α)) ∧
    (∀ β ∈ α, ¬ ∃ v ∈ S, v ∈ S ∧ ∃ a u, fseq_end_sat_l(w,v,s,u) ∧ kpair0_sat_l(u,a,β))⟫ using I
  case value =>
    intro s ss
    obtain ⟨t,ts,tm⟩ := minimal s ss
    refine ⟨t,ts,tm,?_⟩
    intro v vm
    obtain ⟨α,αη,tc,tLeast⟩ := tm
    obtain ⟨β,βη,vc,vLeast⟩ := vm
    rcases oη.compare_eq_l Z.1 αη βη with rfl | ab | ba
    · exact gh_chart_next_unique Z read tc vc
    · exact (vLeast α ab ⟨t,tc.1,tc⟩).elim
    · exact (tLeast β ba ⟨v,vc.1,vc⟩).elim
  exact ⟨S,N,read,nf,law⟩

#print axioms gh_chart_extendible_successor


set_predicate GhChartLeftmost / ghChartLeftmost_m (w Q F T c b) in M using I, Z.1 :=
  ⟪(Formula.satisfies_isFunctionFromTo_iff(b,w,Q) ∧ Branch_d(F,T,b) ∧ Formula.satisfies_isLeftFunctionProjection_iff(c,b,w,w)) ∧
    (∀ n ∈ w, ∀ a u α, rd_entry0_sat_l(n,u,b) → kpair0_sat_l(u,a,α) →
      ∀ p, (Formula.satisfies_isFunctionFromTo_iff(p,w,Q) ∧ Branch_d(F,T,p) ∧ Formula.satisfies_isLeftFunctionProjection_iff(c,p,w,w)) →
      (∀ k ∈ n, ∀ x, rd_entry0_sat_l(k,x,b) → rd_entry0_sat_l(k,x,p)) →
      ∀ v β, rd_entry0_sat_l(n,v,p) → kpair0_sat_l(v,a,β) → ¬ β ∈ α)⟫

/-- A nonempty fixed-chart fibre has a literal branch at which every
next ordinal label is minimized among full branches agreeing on the
past. The omega iteration is of an actual set function in ZF. -/
theorem gh_chart_leftmost_exists {w η Q F T c : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η)
    (prod : M.IsCartesianProduct I Q w η) (fs : Fseq_space_d I w Q F)
    (hit : Tp_projection_d I w w Q F T c) :
    ∃ b, GhChartLeftmost Z w Q F T c b := by
  obtain ⟨b₀,b₀f,b₀t,cp₀⟩ := hit
  obtain ⟨S,N,kernel,nf,read⟩ := gh_chart_extendible_successor (c := c) (T := T) Z hw oη prod fs
  obtain ⟨z,ze,zw⟩ := hw.1.1
  have zs := (kernel z).mpr ⟨(fs z).mpr ⟨z,zw,ds_empty_fun_l I ze⟩,
    b₀,⟨b₀f,b₀t,cp₀⟩,fun x xz => (ze x xz).elim⟩
  obtain ⟨H,hf,zero,steps⟩ := ZFC.iterate_l I Z hw nf zs
  have step {s t} (st : Rd_entry_d s t N) : Step_d I w s t := by
    obtain ⟨_,a,_,⟨_,x,u,e,xa⟩,_⟩ := (read s t).mp st
    exact ⟨u,e⟩
  obtain ⟨b,bf,pathAt⟩ := ds_path_run_l I Z hw
    (fun s ss => (fs s).mp ((kernel s).mp ss).1) hf ze zero
    (fun n m s t succ ns mt => step (steps n m s t succ ns mt))
  have bt : Branch_d (M := M) F T b := by
    apply (tree_branch_l I Z hw fs bf).mpr
    intro n nw
    obtain ⟨s,ss,ns⟩ := hf.2.2 n nw
    obtain ⟨sF,p,⟨_,pt,_⟩,sp⟩ := (kernel s).mp ss
    exact ⟨s,pt s sF sp,(ds_restrict_iff_l I (pathAt n s ns).1 bf.1).mpr (pathAt n s ns).2⟩
  have compatible {n u} (nu : Rd_entry_d n u b) :
      ∃ p, GhChartBranch Z w Q F T c p ∧ Rd_entry_d n u p := by
    obtain ⟨m,sm,mw⟩ := hw.1.2 n (bf.input_mem_of_pairMember nu)
    obtain ⟨t,ts,mt⟩ := hf.2.2 m mw
    obtain ⟨tf,tb⟩ := pathAt m t mt
    obtain ⟨v,_,nv⟩ := tf.2.2 n sm.predecessor_mem
    have eq := bf.1.2 n v u (nv.elim (fun x hx => ⟨x,hx.1,tb x hx.2⟩)) nu
    obtain ⟨_,p,full,tp⟩ := (kernel t).mp ts
    exact ⟨p,full,eq ▸ nv.elim (fun x hx => ⟨x,hx.1,tp x hx.2⟩)⟩
  have cp : M.IsLeftFunctionProjection I c b w w := by
    refine ⟨cp₀.1,fun n a => ⟨?_,?_⟩⟩
    · intro na
      obtain ⟨u,_,nu⟩ := bf.2.2 n (cp₀.1.input_mem_of_pairMember na)
      obtain ⟨p,⟨pf,_,pl⟩,pu⟩ := compatible nu
      obtain ⟨v,α,pv,va⟩ := (pl.2 n a).mp na
      exact ⟨u,α,nu,pf.1.2 n v u pv pu ▸ va⟩
    · rintro ⟨u,α,nu,ua⟩
      obtain ⟨p,⟨_,_,pl⟩,pu⟩ := compatible nu
      exact (pl.2 n a).mpr ⟨u,α,pu,ua⟩
  refine ⟨b,⟨bf,bt,cp⟩,?_⟩
  intro n nw a u α nu ua p fp same v β nv va
  obtain ⟨m,sm,mw⟩ := hw.1.2 n nw
  obtain ⟨s,_,ns⟩ := hf.2.2 n nw
  obtain ⟨t,_,mt⟩ := hf.2.2 m mw
  obtain ⟨sf,sb⟩ := pathAt n s ns
  obtain ⟨_,tb⟩ := pathAt m t mt
  obtain ⟨_,γ,_,⟨_,a',u',e,u'a⟩,least⟩ := (read s t).mp (steps n m s t sm ns mt)
  have nu' : Rd_entry_d n u' t := (Fseq_end_d.entries_l I Z.1 e sf.2.1 n u').mpr (.inr ⟨rfl,rfl⟩)
  obtain rfl : u' = u := bf.1.2 n u' u (nu'.elim (fun x hx => ⟨x,hx.1,tb x hx.2⟩)) nu
  obtain rfl : γ = α := (kpair_injective_l M u'a ua).2
  have sp : M.MemberSubset s p := by
    intro x xs
    obtain ⟨k,d,kd⟩ := sf.1.1 x xs
    have kdp := same k (sf.input_mem_of_pairMember ⟨x,kd,xs⟩) d ⟨x,kd,sb x xs⟩
    obtain ⟨y,ky,yp⟩ := kdp
    exact kpair_unique_l M Z.1 ky kd ▸ yp
  obtain ⟨m',t',mw',tf',tp',te'⟩ := gh_chart_prefix_step Z hw nw fp.1 sf sp nv
  have ts' := (kernel t').mpr ⟨(fs t').mpr ⟨m',mw',tf'⟩,p,fp,tp'⟩
  exact fun ba => least β ba ⟨t',ts',ts',a,v,te',va⟩


/-- The genuine least branch is uniquely determined by the row tree
and the fixed chart, enabling unique Replacement over the countable
matrix of row pairs without any countable choice axiom. -/
theorem gh_chart_leftmost_unique {w η Q F T c b d : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η)
    (prod : M.IsCartesianProduct I Q w η)
    (B : GhChartLeftmost Z w Q F T c b) (D : GhChartLeftmost Z w Q F T c d) : b = d := by
  obtainₛ A, read := ⟪n ∈ w | ∃ u v,
    rd_entry0_sat_l(n,u,b) ∧ rd_entry0_sat_l(n,v,d) ∧ ¬ (u = v)⟫ using I
  have bf := B.1.1
  have df := D.1.1
  have none : ∀ n, ¬ M.mem n A := by
    intro n na
    obtain ⟨k,ka,min⟩ := KP.mem_minimal_exists_d K ⟨n,na⟩
    obtain ⟨kw,u,v,ku,kv,neq⟩ := (read k).mp ka
    obtain ⟨a,_,α,αη,ua⟩ := (prod u).mp (bf.output_mem_of_pairMember ku)
    obtain ⟨a',_,β,βη,va⟩ := (prod v).mp (df.output_mem_of_pairMember kv)
    have ea : a' = a := B.1.2.2.1.1.2 k a' a
      ((D.1.2.2.2 k a').mpr ⟨v,β,kv,va⟩)
      ((B.1.2.2.2 k a).mpr ⟨u,α,ku,ua⟩)
    subst a'
    have same {l x} (lk : M.mem l k) (lx : Rd_entry_d l x b) : Rd_entry_d l x d := by
      have lw := (hw.isOrdinal K).transitive k kw l lk
      obtain ⟨x',_,lx'⟩ := df.2.2 l lw
      have eq : x = x' := Classical.byContradiction
        (fun ne => min l ((read l).mpr ⟨lw,x,x',lx,lx',ne⟩) lk)
      exact eq.symm ▸ lx'
    have same' {l x} (lk : M.mem l k) (lx : Rd_entry_d l x d) : Rd_entry_d l x b := by
      have lw := (hw.isOrdinal K).transitive k kw l lk
      obtain ⟨x',_,lx'⟩ := bf.2.2 l lw
      have eq : x' = x := Classical.byContradiction
        (fun ne => min l ((read l).mpr ⟨lw,x',x,lx',lx,ne⟩) lk)
      exact eq ▸ lx'
    rcases oη.compare_eq_l Z.1 αη βη with rfl | ab | ba
    · exact neq (kpair_unique_l M Z.1 ua va)
    · exact D.2 k kw a v β kv va b B.1 (fun _ lk _ edge => same' lk edge) u α ku ua ab
    · exact B.2 k kw a u α ku ua d D.1 (fun _ lk _ edge => same lk edge) v β kv va ba
  refine bf.1.1.eq_of_pairMember_iff Z.1 df.1.1 (fun n u => ⟨?_,?_⟩)
  · intro nu
    have nw := bf.input_mem_of_pairMember nu
    obtain ⟨v,_,nv⟩ := df.2.2 n nw
    have eq : u = v := Classical.byContradiction
      (fun ne => none n ((read n).mpr ⟨nw,u,v,nu,nv,ne⟩))
    exact eq.symm ▸ nv
  · intro nu
    have nw := df.input_mem_of_pairMember nu
    obtain ⟨v,_,nv⟩ := bf.2.2 n nw
    have eq : v = u := Classical.byContradiction
      (fun ne => none n ((read n).mpr ⟨nw,v,u,nv,nu,ne⟩))
    exact eq ▸ nv

#print axioms gh_chart_leftmost_exists
#print axioms gh_chart_leftmost_unique


/-- Collect the canonically selected branches for the actual omega
table of signed row-atom trees. Each row is forced by uniqueness;
no choice principle is used on sets of ordinal sequences. -/
theorem gh_chart_leftmost_row_array {w η Q F c D X : M.Domain}
    (hw : M.IsOmega w) (oη : M.IsOrdinal η)
    (prod : M.IsCartesianProduct I Q w η) (fs : Fseq_space_d I w Q F)
    (df : M.IsSetFunctionFromTo I D w X)
    (hits : ∀ i T, Rd_entry_d i T D → Tp_projection_d I w w Q F T c) :
    ∃ W B, M.IsFunctionSpace I W w Q ∧ M.IsSetFunctionFromTo I B w W ∧
      ∀ i b, Rd_entry_d i b B ↔ M.mem i w ∧
        ∃ T, Rd_entry_d i T D ∧ GhChartLeftmost Z w Q F T c b := by
  obtain ⟨W,space⟩ := ZF.exists_functionSpace Z I w Q
  obtainₛ (point) B, bf, law := ⟪i ∈ w ↦ b ∈ W |
    ∃ T, rd_entry0_sat_l(i,T,D) ∧
      ((Formula.satisfies_isFunctionFromTo_iff(b,w,Q) ∧ Branch_d(F,T,b) ∧
          Formula.satisfies_isLeftFunctionProjection_iff(c,b,w,w)) ∧
        (∀ n ∈ w, ∀ a u α, rd_entry0_sat_l(n,u,b) → kpair0_sat_l(u,a,α) →
          ∀ p, (Formula.satisfies_isFunctionFromTo_iff(p,w,Q) ∧ Branch_d(F,T,p) ∧
            Formula.satisfies_isLeftFunctionProjection_iff(c,p,w,w)) →
          (∀ k ∈ n, ∀ x, rd_entry0_sat_l(k,x,b) → rd_entry0_sat_l(k,x,p)) →
          ∀ v β, rd_entry0_sat_l(n,v,p) → kpair0_sat_l(v,a,β) → ¬ β ∈ α))⟫ using I
  case value =>
    intro i iw
    obtain ⟨T,_,iT⟩ := df.2.2 i iw
    obtain ⟨b,least⟩ := gh_chart_leftmost_exists Z hw oη prod fs (hits i T iT)
    refine ⟨b,(space b).mpr least.1.1,⟨T,iT,least⟩,?_⟩
    rintro b' ⟨T',iT',least'⟩
    obtain rfl : T' = T := df.1.2 i T' T iT' iT
    exact gh_chart_leftmost_unique Z hw oη prod least least'
  exact ⟨W,B,space,bf,law⟩

#print axioms gh_chart_leftmost_row_array

end UltimateL.Intro.RankMarker
