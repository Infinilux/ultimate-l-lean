import UltimateL_WoodinGHOrdinalGameArena

/-! The challenger's table yields an actual second-player strategy.
If its real output were positive, a single branch would follow the voted
moves at every stage. The nonempty internal set of ranks appearing on
this very branch has a least element, contradicted at its successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhVotedPath / ghVotedPath_m (w α p C D S τ σ x b n z) in M using Z.1 :=
  ⟪∃ s r a, GhArenaNode(w,p,C,D,S,z,s,r) ∧ Fn0_d(n,α,s) ∧ s ⊆ x ∧ r ⊆ b ∧
    rd_entry0_sat_l(s,a,σ) ∧ rd_entry0_sat_l(z,a,τ)⟫

variable {w α R H P V F B x y b q σ n z : M.Domain}
variable (A : GhOrdinalArena Z w α R H P V F B)
variable (G : GhSafetySolution (M:=M) A.W α A.E)

theorem gh_voted_state
    (yf : Fn0_d w w y) (xy : Rd_entry_d x y F) (bf : Fn0_d w A.lift.p b)
    (qf : Fn0_d w A.lift.D q) (br : Branch_d A.lift.H A.lift.S q) (zip : Td_zip_d y b q)
    (nw : M.mem n w) (hit : GhBranchBallot (M:=M) w α A.lift.p A.C G.τ σ x n b) :
    ∃ z, M.mem z A.W ∧ GhVotedPath (M:=M) w α A.lift.p A.C A.lift.D A.lift.S G.τ σ x b n z := by
  obtain ⟨s,t,k,a,r,sf,sx,st,tf,sa,rf,rb,z,zr,za⟩ := hit
  obtain ⟨_,_,l,lw,_,tf',_,seen,_⟩ := A.read s t st
  obtain rfl := gh_ordinal_game_length Z tf tf'
  have tc := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K yf).1).mpr (seen x y xy sx)
  have rc := (ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K bf).1).mpr rb
  obtain ⟨u,uf,uc,_⟩ := ds_prefix_l J Z A.real.1 (fn0_function_l K qf) lw
  have us := br u ((A.lift.space u).mpr ⟨k,lw,uf⟩)
    ((ds_restrict_iff_l J uf (fn0_function_l K qf).1).mp uc)
  have sh := (A.hist s).mpr ⟨n,nw,fn0_function_l K sf⟩
  exact ⟨z,A.state Z sh lw rf zr,s,r,a,⟨zr,k,lw,t,st,tf,rf,u,us,
    fn0_of_function_l K uf,zip.restrict_l Z tc rc uc⟩,sf,sx,rb,sa,za⟩

theorem gh_voted_root
    (hit : GhVotedPath (M:=M) w α A.lift.p A.C A.lift.D A.lift.S G.τ σ x b A.e z) :
    z = A.o := by
  obtain ⟨s,r,_,⟨zr,k,_,t,st,tf,rf,_⟩,sf,_⟩ := hit
  obtain ⟨m,_,j,_,sf',tf',jm,_⟩ := A.read s t st
  have me := gh_ordinal_game_length Z sf' sf
  have kj := gh_ordinal_game_length Z tf tf'
  exact A.zero_state Z sf (kj.symm ▸ me ▸ jm) rf zr

set_option maxHeartbeats 1250000 in
theorem gh_voted_next {m z' i : M.Domain}
    (xf : Fn0_d w α x) (bf : Fn0_d w A.lift.p b) (sf : Fn0_d H α σ)
    (obeys : GhOrdinalPlay (M:=M) false w α H V σ x)
    (nw : M.mem n w) (mw : M.mem m w) (succ : M.SuccessorOf m n)
    (zw : M.mem z A.W) (zw' : M.mem z' A.W)
    (before : GhVotedPath (M:=M) w α A.lift.p A.C A.lift.D A.lift.S G.τ σ x b n z)
    (after : GhVotedPath (M:=M) w α A.lift.p A.C A.lift.D A.lift.S G.τ σ x b m z')
    (zi : Rd_entry_d z i G.D) : ∃ j, M.mem j i ∧ Rd_entry_d z' j G.D := by
  obtain ⟨s,r,a,node,fs,sx,rb,sa,za⟩ := before
  obtain ⟨s',r',_,node',fs',sx',rb',_⟩ := after
  have ss' := gh_game_prefix_sub Z xf fs fs' sx sx' (fun j jn => (succ j).mpr (.inl jn))
  have rr' : M.MemberSubset r r' := by
    obtain ⟨_,k,_,t,st,tf,rf,_⟩ := node
    obtain ⟨_,k',_,t',st',tf',rf',_⟩ := node'
    exact gh_game_prefix_sub Z bf rf rf' rb rb'
      (gh_ordinal_schedule_mono Z (A.read s t st) (A.read s' t' st') ss' tf tf')
  refine G.down z a za i zi z' zw' ((A.edge z a z').mpr ⟨zw,(G.moves.bound_l za).2,zw',
    s,r,s',r',n,nw,m,mw,node,node',fs,fs',succ,ss',rr',?_⟩)
  intro turn
  obtain ⟨a',aa',u,p,us⟩ := fs'.2.1 n succ.predecessor_mem
  have same := obeys n nw turn s (sf.bound_l sa).1 fs sx a' aa' ⟨u,p,sx' u us⟩
  obtain rfl := (fn0_function_l K sf).1.2 _ _ _ sa same
  exact ⟨u,p,us⟩


set_option maxHeartbeats 1100000 in
theorem gh_voted_impossible (loses : ∃ i, Rd_entry_d A.o i G.D)
    (xf : Fn0_d w α x) (bf : Fn0_d w A.lift.p b) (sf : Fn0_d H α σ)
    (obeys : GhOrdinalPlay (M:=M) false w α H V σ x)
    (along : ∀ n, M.mem n w → ∃ z, M.mem z A.W ∧
      GhVotedPath (M:=M) w α A.lift.p A.C A.lift.D A.lift.S G.τ σ x b n z) : False := by
  let p := A.lift.p
  let C := A.C
  let D := A.lift.D
  let S := A.lift.S
  let W := A.W
  let τ := G.τ
  let ρ := G.D
  let δ := G.δ
  obtainₛ Y,law := ⟪i ∈ δ | ∃ n ∈ w, ∃ z ∈ W,
    GhVotedPath(w,α,p,C,D,S,τ,σ,x,b,n,z) ∧ rd_entry0_sat_l(z,i,ρ)⟫
  obtain ⟨i,oi⟩ := loses
  obtain ⟨z,zw,start⟩ := along A.e A.ew
  have zi : Rd_entry_d z i G.D := (gh_voted_root Z A G start).symm ▸ oi
  have iy := (law i).mpr ⟨(G.bounds z i zi).2,A.e,A.ew,z,zw,start,zi⟩
  obtain ⟨l,ly,min⟩ := KP.mem_minimal_exists_d K ⟨i,iy⟩
  obtain ⟨_,n,nw,u,uw,current,ul⟩ := (law l).mp ly
  obtain ⟨m,succ,mw⟩ := A.real.1.1.2 n nw
  obtain ⟨v,vw,next⟩ := along m mw
  obtain ⟨j,jl,vj⟩ := gh_voted_next Z A G xf bf sf obeys nw mw succ uw vw current next ul
  exact min j ((law j).mpr ⟨(G.bounds v j vj).2,m,mw,v,vw,next,vj⟩) jl

set_option maxHeartbeats 1450000 in
theorem gh_ordinal_second_wins (loses : ∃ i, Rd_entry_d A.o i G.D) :
    ∃ σ, Fn0_d H α σ ∧ ∀ x, Fn0_d w α x → Gm_follows_d J false w σ x →
      ¬ ∃ y, M.mem y B ∧ Rd_entry_d x y F := by
  have total s (sh : M.mem s H) k (kw : M.mem k w) r (rf : Fn0_d k A.lift.p r) :
      ∃ a, M.mem a α ∧ GhDecoratedMove (M:=M) G.τ s r a := by
    obtain ⟨z,zr⟩ := J.total s r
    obtain ⟨a,aa,za⟩ := G.moves.2.1 z (A.state Z sh kw rf zr)
    exact ⟨a,aa,z,zr,za⟩
  obtain ⟨σ,sf,vote⟩ := gh_ordinal_ballot_table Z A.lift.ak A.lift.index A.schedule
    A.lift.table A.lift.measures G.moves total
  refine ⟨σ,sf,?_⟩
  rintro x xf follows ⟨y,yb,xy⟩
  have yf := fn0_of_function_l K ((A.real.2 y).mp (A.cont.1.bound_l xy).2)
  obtain ⟨N,_,tower⟩ := gh_normalized_prefix_tower Z A.real.1 A.lift.index A.lift.table yf
  obtain ⟨full⟩ := A.lift.lift y yf yb N tower
  have agrees s (sx : M.MemberSubset s x) t (st : Rd_entry_d s t A.C) : M.MemberSubset t y := by
    obtain ⟨_,_,_,_,_,_,_,known,_⟩ := A.read s t st
    exact known x y xy sx
  obtain ⟨b,q,bf,qf,br,zip,hit⟩ := gh_ordinal_ballot_branch Z A.real.1 A.lift.wk A.hist
    A.lift.index A.schedule A.lift.measures sf vote xf agrees tower full
  have obeys : GhOrdinalPlay (M:=M) false w α H V σ x := by
    intro n nw turn s _ fs sx a _ na
    have odd := mt ((gs_parity_iff_l Z A.real.1).mp A.parity n nw).mpr turn
    exact follows n nw odd s ((ds_restrict_iff_l J (fn0_function_l K fs)
      (fn0_function_l K xf).1).mpr sx) a na
  exact gh_voted_impossible Z A G loses xf bf sf obeys
    (fun n nw => gh_voted_state Z A G yf xy bf qf br zip nw (hit n nw))

#print axioms gh_voted_impossible
#print axioms gh_ordinal_second_wins
end UltimateL.Intro.RankMarker
