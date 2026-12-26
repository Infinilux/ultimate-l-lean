import UltimateL_WoodinGHOrdinalGameGuide

/-! Project the guided safety replies onto the original move histories.
Legality, including agreement with the very same guide, is proved by
internal induction along every complete play following the projected table. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhProposedMove / ghProposedMove_m (w α N X d s a) in M using Z.1 :=
  ⟪a ∈ α ∧ ∃ z u t r, ∃ n ∈ w, GhLocated(N,s,z) ∧ GhSafetyEdge(X,z,d,u) ∧
    kpair0_sat_l(u,t,r) ∧ Fn0_d(n,α,s) ∧ rd_entry0_sat_l(n,a,t)⟫

variable {w α R H P V F B s r z n x σ : M.Domain}
variable (A : GhOrdinalArena Z w α R H P V F B)
variable (G : GhSafetySolution (M:=M) A.W α A.E)
variable (U : GhFirstGuide Z A G)

theorem gh_guide_node (zn : M.mem z U.N) (zr : KPair_d M z s r) :
    GhArenaNode (M:=M) w A.lift.p A.C A.lift.D A.lift.S z s r := by
  obtain ⟨t,edge⟩ := U.policy.move z (U.sub z zn) (U.live z zn) A.d A.da
  obtain ⟨_,_,_,s',r',_,_,_,_,_,_,node,_⟩ :=
    (A.edge z A.d t).mp (U.policy.good z A.d t edge).2.1
  obtain ⟨rfl,rfl⟩ := J.injective zr node.1
  exact node

theorem gh_proposed_unique {a b : M.Domain}
    (p : GhProposedMove (M:=M) w α U.N U.X A.d s a)
    (q : GhProposedMove (M:=M) w α U.N U.X A.d s b) : a = b := by
  obtain ⟨_,z,u,t,r,n,nw,loc,edge,ur,fs,na⟩ := p
  obtain ⟨_,z',u',t',r',m,_,loc',edge',ur',fs',nb⟩ := q
  obtain rfl := gh_ordinal_game_length Z fs fs'
  obtain rfl := gh_guide_unique Z A G U n nw s fs z z' loc loc'
  obtain rfl := U.policy.unique z A.d u u' edge edge'
  obtain ⟨rfl,rfl⟩ := J.injective ur ur'
  obtain ⟨_,_,_,_,_,l,h,_,_,_,_,_,node,_,ft,_⟩ :=
    (A.edge z A.d u).mp (U.policy.good z A.d u edge).2.1
  obtain ⟨rfl,rfl⟩ := J.injective ur node.1
  exact (fn0_function_l K ft).1.2 _ _ _ na nb

set_option maxHeartbeats 900000 in
theorem gh_first_table :
    ∃ σ, Fn0_d H α σ ∧ ∀ s a, M.mem s H →
      GhProposedMove (M:=M) w α U.N U.X A.d s a → Rd_entry_d s a σ := by
  let N := U.N
  let X := U.X
  let d := A.d
  obtainₛ (point) σ,sf,read := ⟪s ∈ H ↦ a ∈ α | GhProposedMove(w,α,N,X,d,s,a) ∨
    ((¬ ∃ b, GhProposedMove(w,α,N,X,d,s,b)) ∧ a = d)⟫ using J
  case value =>
    intro s _
    by_cases ex : ∃ b, GhProposedMove (M:=M) w α N X d s b
    · obtain ⟨b,p⟩ := ex
      refine ⟨b,p.1,.inl p,?_⟩
      rintro a (q|⟨bad,_⟩)
      · exact gh_proposed_unique Z A G U p q
      · exact (bad ⟨b,p⟩).elim
    · refine ⟨d,A.da,.inr ⟨ex,rfl⟩,?_⟩
      rintro a (p|⟨_,eq⟩)
      · exact (ex ⟨a,p⟩).elim
      · exact eq.symm
  exact ⟨σ,fn0_of_function_l K sf,fun s a sh p => (read s a).mpr ⟨sh,.inl p⟩⟩

include Z in
theorem gh_game_append_eq {m α n s t v a : M.Domain} (step : M.SuccessorOf m n)
    (sf : Fn0_d n α s) (tf : Fn0_d m α t) (vf : Fn0_d m α v)
    (st : M.MemberSubset s t) (sv : M.MemberSubset s v)
    (ta : Rd_entry_d n a t) (va : Rd_entry_d n a v) : t = v := by
  have ft := fn0_function_l K tf
  have fv := fn0_function_l K vf
  have agree j (jm : M.mem j m) : ∃ b, Rd_entry_d j b t ∧ Rd_entry_d j b v := by
    rcases (step j).mp jm with jn|eq
    · obtain ⟨b,_,p,pr,ps⟩ := sf.2.1 j jn
      exact ⟨b,⟨p,pr,st p ps⟩,⟨p,pr,sv p ps⟩⟩
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      exact ⟨a,ta,va⟩
  apply ft.1.1.eq_of_pairMember_iff Z.1 fv.1.1
  intro j b
  constructor
  · intro jt
    obtain ⟨c,tc,vc⟩ := agree j (ft.input_mem_of_pairMember jt)
    exact ft.1.2 j c b tc jt ▸ vc
  · intro jv
    obtain ⟨c,tc,vc⟩ := agree j (fv.input_mem_of_pairMember jv)
    exact fv.1.2 j c b vc jv ▸ tc

set_option maxHeartbeats 1700000 in
theorem gh_guide_along (sf : Fn0_d H α σ)
    (read : ∀ s a, M.mem s H → GhProposedMove (M:=M) w α U.N U.X A.d s a → Rd_entry_d s a σ)
    (xf : Fn0_d w α x) (follows : Gm_follows_d J true w σ x) :
    ∀ n, M.mem n w → ∃ s z, Fn0_d n α s ∧ M.MemberSubset s x ∧ GhLocated (M:=M) U.N s z := by
  let N := U.N
  apply A.real.1.induction (fun n => ∃ s z, Fn0_d n α s ∧ M.MemberSubset s x ∧ GhLocated (M:=M) N s z)
  · obtainₛ T,law := ⟪n ∈ w | ∃ s z, Fn0_d(n,α,s) ∧ s ⊆ x ∧ GhLocated(N,s,z)⟫
    exact ⟨T,law⟩
  · intro n empty
    have eq := Z.1.eq_of_same_members n A.e fun j => ⟨fun h => (empty j h).elim,fun h => (A.zero j h).elim⟩
    rw [eq]
    exact ⟨A.e,A.o,gh_empty_word A.zero α,fun i ie => (A.zero i ie).elim,U.start,A.e,A.root⟩
  · rintro n nw ⟨s,z,fs,sx,loc⟩ m succ
    obtain ⟨b,ba,nb⟩ := xf.2.1 n nw
    have query : ∃ a, M.mem a α ∧ (M.mem n V → a = A.d) ∧ (¬ M.mem n V → a = b) := by
      by_cases owns : M.mem n V
      · exact ⟨A.d,A.da,fun _ => rfl,fun h => (h owns).elim⟩
      · exact ⟨b,ba,fun h => (owns h).elim,fun _ => rfl⟩
    obtain ⟨a,aa,gate,copy⟩ := query
    obtain ⟨u,edge⟩ := U.policy.move z (U.sub z loc.1) (U.live z loc.1) a aa
    obtain ⟨_,_,_,s',r,t,c,i,_,j,jw,node,node',fs',ft,suc,st,_,turn⟩ :=
      (A.edge z a u).mp (U.policy.good z a u edge).2.1
    obtain ⟨r',zr⟩ := loc.2
    obtain ⟨rfl,rfl⟩ := J.injective zr node.1
    obtain rfl := gh_ordinal_game_length Z fs fs'
    obtain rfl := Structure.SuccessorOf.eq Z.1 succ suc
    have un := U.next z loc.1 u ⟨s,r',n,nw,a,aa,zr,fs,fun h => gate h ▸ fun _ => Iff.rfl,edge⟩
    have tb : Rd_entry_d n b t := by
      by_cases owns : M.mem n V
      · obtain rfl : a = A.d := gate owns
        obtain ⟨v,va,nv⟩ := ft.2.1 n succ.predecessor_mem
        have sh := (A.hist s).mpr ⟨n,nw,fn0_function_l K fs⟩
        have sv := read s v sh ⟨va,z,u,t,c,n,nw,loc,edge,node'.1,fs,nv⟩
        have even := ((gs_parity_iff_l Z A.real.1).mp A.parity n nw).mp owns
        have sb := follows n nw even s ((ds_restrict_iff_l J (fn0_function_l K fs)
          (fn0_function_l K xf).1).mpr sx) b nb
        exact (fn0_function_l K sf).1.2 s v b sv sb ▸ nv
      · exact copy owns ▸ turn owns
    obtain ⟨v,fv,vc,_⟩ := ds_prefix_l J Z A.real.1 (fn0_function_l K xf) jw
    have vx := (ds_restrict_iff_l J fv (fn0_function_l K xf).1).mp vc
    have vf := fn0_of_function_l K fv
    have sv := gh_game_prefix_sub Z xf fs vf sx vx (fun l ln => (succ l).mpr (.inl ln))
    obtain rfl := gh_game_append_eq Z succ fs ft vf st sv tb ((vc.2 n b).mpr ⟨succ.predecessor_mem,nb⟩)
    exact ⟨t,u,ft,vx,un,c,node'.1⟩

#print axioms gh_first_table
#print axioms gh_guide_along
end UltimateL.Intro.RankMarker
