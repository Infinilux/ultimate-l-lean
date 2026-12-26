import UBOrdHomSection
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ x y N R U π K₀ Ctab' D ρ root : M.Domain}

set_predicate HomReqLarge / homReqLarge_m (N K₀ D n) in M :=
  ⟪∃ k C μ, rd_entry0_sat_l(n,k,K₀) ∧ rd_entry0_sat_l(n,C,D) ∧
    rd_entry0_sat_l(k,μ,N) ∧ C ∈ μ⟫

set_option maxHeartbeats 1800000 in
include Z in
theorem hom_run_requests_large
    (hw : M.IsOmega w) (empty : ∀ b, ¬ M.mem b e) (ew : M.mem e w)
    (real : Baire_d J w R) (runs : M.IsFunctionSpace J U w γ)
    (finite : Fseq_space_d J w γ F) (words : Fseq_space_d J w p V)
    (clock : Fn0_d F w L)
    (cl : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (ofn : Fn0_d F I O) (ol : ∀ s v,Rd_entry_d s v O → OrdPrefixOut (M:=M) w R U π L s v)
    (tab : Fn0_d I Ctab Utab)
    (rows : ∀ v k μ,M.mem k w → Fn0_d k w v → Rd_entry_d v μ Utab →
      ∃ X,Rq_words_d k p X ∧ Maximal_d (ℳ:=M) X μ ∧ Ed_complete_d κ X μ)
    (isUltra : ∀ v U,Rd_entry_d v U Utab → ∃ X,Maximal_d (ℳ:=M) X U)
    (γk : M.mem γ κ)
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (start : HomState (M:=M) e e e root) (rootq : M.mem root Q)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (τfn : Fn0_d S γ τ)
    (vote : ∀ s a,Rd_entry_d s a ρ → HomVoteChoice (M:=M) w γ p q L O T e Q τ Utab d s a)
    (xf : Fn0_d w γ x) (yr : M.mem y R) (xy : Rd_entry_d x y π)
    (follow : Gm_follows_d J false w ρ x)
    (nf : Fn0_d w Ctab N)
    (nr : ∀ n U,Rd_entry_d n U N ↔ M.mem n w ∧ PrefixMeasureRow_d w y Utab n U)
    (sec : ∀ n,M.mem n w → ∃ E,Td_section_test_d w p q T y N n E)
    (coh : Td_coherent_tower_d p N)
    (kf : Fn0_d w w K₀) (df : Fn0_d w Ctab' D)
    (kr : ∀ n k,Rd_entry_d n k K₀ ↔ M.mem n w ∧ HomRunClock (M:=M) γ x L n k)
    (dr : ∀ n C,Rd_entry_d n C D → HomRunReqSet Z w γ p q L O T e Q τ x n C) :
    ∀ n k C,Rd_entry_d n k K₀ → Rd_entry_d n C D → ∃ μ,Rd_entry_d k μ N ∧ M.mem C μ := by
  have ctx n (nw : M.mem n w) :
      ∃ s k v μ a X E' C,Fn0_d n γ s ∧ M.MemberSubset s x ∧ M.mem s F ∧
        Rd_entry_d s k L ∧ Rd_entry_d n k K₀ ∧ Rd_entry_d s v O ∧ Rd_entry_d v μ Utab ∧
        Rd_entry_d k μ N ∧ Rd_entry_d n a x ∧
        Rq_words_d k p X ∧ Maximal_d (ℳ:=M) X μ ∧ Ed_complete_d κ X μ ∧
        M.mem E' μ ∧ (∀ b,M.mem b E' → HomLegal (M:=M) w p q L O T s b) ∧
        Rd_entry_d n C D ∧ (∀ b,M.mem b C ↔ HomRequest Z w γ p q L O T e Q τ n s a b) := by
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sr
    have sF := (finite s).mpr ⟨n,nw,sf⟩
    obtain ⟨k,kw,sk⟩ := clock.2.1 s sF
    have nk := (kr n k).mpr ⟨nw,s,⟨fn0_of_function_l K sf,sx⟩,sk⟩
    obtain ⟨v,vi,sv⟩ := ofn.2.1 s sF
    obtain ⟨μ,_,vu⟩ := tab.2.1 v vi
    obtain ⟨a,_,na⟩ := xf.2.1 n nw
    obtain ⟨C,_,nC⟩ := df.2.1 n nw
    obtain ⟨vf,_⟩ := output_is_actual_prefix Z hw real runs clock cl (ol s v sv) sk xf sx yr xy
    obtain ⟨X,wx,mx,cp⟩ := rows v k μ kw vf vu
    obtain ⟨ku,X',E',wx',eu,legal⟩ :=
      hom_actual_section Z hw real runs clock cl ol xf yr xy nf nr sec sx sk sv vu
    exact ⟨s,k,v,μ,a,X,E',C,fn0_of_function_l K sf,sx,sF,sk,nk,sv,vu,ku,na,wx,mx,cp,eu,legal,nC,
      run_req_read Z xf (dr n C nC) ⟨fn0_of_function_l K sf,sx⟩ na⟩
  have zero : HomReqLarge (M:=M) N K₀ D e := by
    obtain ⟨s,k,v,μ,a,X,E',C,sf,sx,sF,sk,nk,sv,vu,ku,na,wx,mx,cp,eu,legal,nC,request⟩ := ctx e ew
    have se : s=e := Z.1.eq_of_same_members s e fun b=>iff_of_false
      (fun bs=>by obtain ⟨i,ie,_⟩ := sf.1 b bs; exact empty i ie) (empty b)
    subst s
    obtain ⟨n,_,ns,kn,_,_⟩ := cl e k sk
    obtain rfl := sf.domain_eq_l Z.1 ns
    have ke : k=e := Z.1.eq_of_same_members k e fun b=>iff_of_false (fun h=>empty b (kn b h)) (empty b)
    subst k
    have sub : M.MemberSubset E' C := by
      intro b be
      have bf := (wx b).mp (mx.1.1 E' eu b be)
      have beq : b=e := Z.1.eq_of_same_members b e fun d=>iff_of_false
        (fun bd=>by obtain ⟨i,ie,_⟩ := bf.1 d bd; exact empty i ie) (empty d)
      subst b
      exact (request e).mpr ⟨⟨legal e be,root,rootq,start⟩,
        fun own=>(own (gm_even_zero_l J Z hw empty)).elim⟩
    have cX : M.MemberSubset C X := by
      intro b bc
      obtain ⟨j,_,sj,bf,_⟩ := ((request b).mp bc).1.1
      obtain rfl := (fn0_function_l K clock).1.2 e j e sj sk
      exact (wx b).mpr bf
    exact ⟨e,C,μ,nk,nC,ku,mx.1.2.2.1 E' C eu sub cX⟩
  have successor n m (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf n m)
      (prior : HomReqLarge (M:=M) N K₀ D m) : HomReqLarge (M:=M) N K₀ D n := by
    obtain ⟨s,k,v,μ,a,X,E₀,C,sf,sx,sF,sk,mk,sv,vu,ku,ma,wx,mx,cp,eu,leg,nC,req⟩ := ctx m mw
    obtain ⟨t,l,u,ν,c,Y,E',D',tf,tx,tF,tl,nl,tu,uv,lv,nc,wy,my,cp',ev,legal,nD,req'⟩ := ctx n nw
    obtain ⟨k',C',μ',mk',mC',ku',cu'⟩ := prior
    obtain rfl := (fn0_function_l K kf).1.2 m k k' mk mk'
    obtain rfl := (fn0_function_l K df).1.2 m C C' nC mC'
    obtain rfl := (fn0_function_l K nf).1.2 k μ μ' ku ku'
    have ts := run_step Z hw (fn0_function_l K xf) nw suc (fn0_function_l K tf) tx
      (fn0_function_l K sf) ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx) ma
    have st := ts.subset_l J
    have kl := clock_monotone Z (γ:=γ) (R:=R) (U:=U) (π:=π) (cl s k sk) (cl t l tl) (clock.bound_l sk).2 st
    obtain ⟨G,gs⟩ := hom_good_set (O:=O) (T:=T) (e:=e) (Q:=Q) (q:=q) Z clock tl wy
    have gy : M.MemberSubset G Y := fun b bg=>by
      obtain ⟨j,_,tj,bf,_⟩ := ((gs b).mp bg).1
      obtain rfl := (fn0_function_l K clock).1.2 t j l tj tl
      exact (wy b).mpr bf
    have gv := ordinal_coherent_clock_step Z coh ku lv kl wx wy mx my cu' ev gy (fun b be ⟨u,uc,ub⟩=>by
      have uv' := (words u).mpr ⟨k,(clock.bound_l sk).2,fn0_function_l K ((wx u).mp (mx.1.1 C cu' u uc))⟩
      have bv := (words b).mpr ⟨l,(clock.bound_l tl).2,fn0_function_l K ((wy b).mp (my.1.1 E' ev b be))⟩
      exact (gs b).mpr (hom_rank_step Z arena attr sig policy digit mw sf sF tF (xf.bound_l ma).2 ts uv' bv ub
        ((req u).mp uc) (legal b be)).1)
    have sub : M.MemberSubset Y V := fun b by'=>(words b).mpr
      ⟨l,(clock.bound_l tl).2,fn0_function_l K ((wy b).mp by')⟩
    have du := hom_request_large Z arena clock ofn tab isUltra τfn sub tF tu uv my cp' γk gv gs req' vote
      (fun own=>follow n nw own t ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K xf).1).mpr tx) c nc)
    exact ⟨l,D',ν,nl,nD,lv,du⟩
  have all n (nw : M.mem n w) : HomReqLarge (M:=M) N K₀ D n := by
    apply Classical.byContradiction
    intro bad
    obtainₛ J₀,js := ⟪i ∈ w | ¬ HomReqLarge(N,K₀,D,i)⟫
    obtain ⟨j,jj,min⟩ := KP.mem_minimal_exists_d K ⟨n,(js n).mpr ⟨nw,bad⟩⟩
    have jw := ((js j).mp jj).1
    have jbad := ((js j).mp jj).2
    have jne : ∃ i,M.mem i j := by
      apply Classical.byContradiction
      intro no
      have eq : j=e := Z.1.eq_of_same_members j e fun i=>iff_of_false (fun ij=>no ⟨i,ij⟩) (empty i)
      exact jbad (eq.symm ▸ zero)
    obtain ⟨m,mw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw jne
    have prior : HomReqLarge (M:=M) N K₀ D m := Classical.byContradiction fun h=>
      min m ((js m).mpr ⟨mw,h⟩) suc.predecessor_mem
    exact jbad (successor j m jw mw suc prior)
  intro n k C nk nC
  obtain ⟨l,D',μ,nl,nD,lu,du⟩ := all n (kf.bound_l nk).1
  obtain rfl := (fn0_function_l K kf).1.2 n k l nk nl
  obtain rfl := (fn0_function_l K df).1.2 n C D' nC nD
  exact ⟨μ,lu,du⟩

#print axioms hom_run_requests_large
end UltimateL.HODSeat.UBScaleSource
