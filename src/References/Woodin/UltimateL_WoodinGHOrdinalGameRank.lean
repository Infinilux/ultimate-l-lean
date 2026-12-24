import UltimateL_WoodinGHInfinitarySources
import UltimateL_WoodinGHOrdinalTwoSmallTrees
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w R θ α η Y F T H σ : M.Domain}

private theorem short_of_injection {β μ f g : M.Domain} (th : Theta I R θ)
    (ob : M.IsOrdinal β) (inj : M.IsSetInjectionFromTo I g β μ)
    (ff : M.IsSetFunctionFromTo I f R μ) (onto : M.IsSetSurjectiveOnto I f R μ) :
    M.mem β θ := by
  obtainₛ P,pp := ⟪R × β⟫ using I
  obtainₛ A,ca := ⟪p ∈ P | ∃ x ∈ R, ∃ b ∈ β, kpair0_sat_l(p,x,b) ∧ ∃ i ∈ μ,
    rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(b,i,g)⟫
  have read x b (xb : Rd_entry_d x b A) : ∃ i, Rd_entry_d x i f ∧ Rd_entry_d b i g := by
    obtain ⟨p,pr,pa⟩ := xb
    obtain ⟨_,_,_,_,_,pr',i,_,xi,bi⟩ := (ca p).mp pa
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    exact ⟨i,xi,bi⟩
  have code : PartialRealCode (M:=M) R β A := by
    constructor
    · intro x _ b _ c _ xb xc
      obtain ⟨i,xi,bi⟩ := read x b xb
      obtain ⟨j,xj,cj⟩ := read x c xc
      obtain rfl := ff.1.2 x i j xi xj
      exact inj.2 b c i bi cj
    · intro b bb
      obtain ⟨i,im,bi⟩ := inj.1.2.2 b bb
      obtain ⟨x,xr,xi⟩ := onto i im
      obtain ⟨p,pr⟩ := I.total x b
      exact ⟨x,xr,p,pr,(ca p).mpr ⟨(pp p).mpr ⟨x,xr,b,bb,pr⟩,x,xr,b,bb,pr,i,im,xi,bi⟩⟩
  have no := partial_code_excludes_theta Z th code
  rcases KP.ordinal_trichotomy_l K ob th.1 with eq|lt|gt
  · exact (no (eq ▸ fun _ => id)).elim
  · exact lt
  · exact (no (ob.transitive.memberSubset gt)).elim

/-- For two ordinal alphabets below Θ, any branchless tree on
their product has a rank below Θ. No DC or regularity of Θ is used. -/
theorem gh_ordinal_game_tree_rank (real : Baire_d I w R) (th : Theta I R θ)
    (lt : M.mem α θ) (et : M.mem η θ) (prod : M.IsCartesianProduct I Y α η)
    (fs : Fseq_space_d I w Y F) (tree : Tree_d (M:=M) F T)
    (no : ∀ q, M.IsSetFunctionFromTo I q w Y → ¬ Branch_d F T q) :
    ∃ β r, M.mem β θ ∧ Cg_rank_d w Y T β r := by
  have common : ∃ b, M.mem b θ ∧ M.MemberSubset α b ∧ M.MemberSubset η b := by
    rcases th.1.compare_eq_l Z.1 lt et with eq|ae|ea
    · exact ⟨α,lt,fun _ => id,eq ▸ fun _ => id⟩
    · exact ⟨η,et,(th.1.mem et).transitive.memberSubset ae,fun _ => id⟩
    · exact ⟨α,lt,fun _ => id,(th.1.mem lt).transitive.memberSubset ea⟩
  obtain ⟨b,bt,ab,eb⟩ := common
  obtain ⟨μ,f,om,wm,bm,ff,onto⟩ := gh_seed_norm Z real th bt
  obtain ⟨s,os,suc⟩ := KP.ordinal_successor_l K om
  have inside (n : M.Domain) (p : n=μ ∨ M.mem n μ) : M.mem n s :=
    p.elim (fun e => e ▸ suc.predecessor_mem) (fun h => (suc n).mpr (.inl h))
  obtain ⟨ν,ns,inf,bs,_⟩ := ZF.common_cardinal_l I Z os (inside w wm) (inside b bm) (inside w wm)
  have vm : M.MemberSubset ν μ := ((suc ν).mp ns).elim om.transitive.memberSubset
    (fun eq n nv => (eq n).mp nv)
  obtain ⟨k,ki⟩ := bs
  obtain ⟨a,ai⟩ := ZF.exists_inclusionInjection Z I ab
  obtain ⟨e',ei⟩ := ZF.exists_inclusionInjection Z I eb
  have size := ZF.infinite_product_l I Z real.1 inf (ZF.exists_compositionInjection Z I ai ki)
    (ZF.exists_compositionInjection Z I ei ki) prod
  obtain ⟨h,inj⟩ := ZF.fseq_bound_l I Z real.1 inf size fs
  obtain ⟨β,r,rank,sur⟩ := gh_wellordered_tree_rank Z real.1 inf.1.1 inj fs tree no
  obtain ⟨_,ci⟩ := ZF.exists_inclusionInjection Z I tree.1
  obtain ⟨_,ep⟩ := ZF.ordinal_image_bound_l I Z inf.1.1 (ZF.exists_compositionInjection Z I ci inj)
    (fn0_function_l K rank.function) sur
  obtain ⟨_,vi⟩ := ZF.exists_inclusionInjection Z I vm
  obtain ⟨_,bi⟩ := ZF.exists_compositionInjection Z I ep vi
  exact ⟨β,r,short_of_injection Z th rank.ordinal bi ff onto,rank⟩

/-- The matching histories of a strategy restrict the opposing tree.
The witness consists of sets and a descending ordinal rank. -/
def GhShortAvoidance (b : Bool) (w α θ Y F T H σ : M.Domain) : Prop :=
  Fn0_d H α σ ∧ ∃ J d U C β r, (∀ n, M.mem n J ↔ M.mem n w ∧ Gm_even_d I w n) ∧
    Tp_left_d I Y α d ∧ (∀ s, M.mem s U ↔ M.mem s H ∧ Cg_follows_d I b w J σ s) ∧
    Tp_filter_d I d F T U C ∧ M.mem β θ ∧ Cg_rank_d w Y C β r

theorem gh_short_avoidance_iff (real : Baire_d I w R) (th : Theta I R θ)
    (lt : M.mem α θ) (et : M.mem η θ) (prod : M.IsCartesianProduct I Y α η)
    (fs : Fseq_space_d I w Y F) (tree : Tree_d (M:=M) F T) (hist : Fseq_space_d I w α H) (b : Bool) :
    GhShortAvoidance Z b w α θ Y F T H σ ↔
    Fn0_d H α σ ∧ ∀ x, Fn0_d w α x → Gm_follows_d I b w σ x → ¬ Tp_projection_d I w α Y F T x := by
  constructor
  · rintro ⟨sf,J,d,U,C,β,r,turn,left,ctl,flt,_,rank⟩
    have cert : Tp_certificate_d Z b w α Y F T H J σ := ⟨sf,d,U,C,β,r,left,ctl,flt,rank⟩
    exact ⟨sf,fun _ xf follows => Tp_certificate_d.avoid_l Z real.1 fs tree hist cert
      (fn0_function_l K xf) ((cg_follows_gm_l Z turn).mpr follows)⟩
  rintro ⟨sf,avoid⟩
  obtainₛ J,turn := ⟪n ∈ w | Gm_even_d(w,n)⟫ using I
  obtain ⟨d,left⟩ := tp_left_l I Z prod
  obtain ⟨U,ctl⟩ := hg_strategy_exists_l Z b w H J σ
  obtain ⟨C,flt⟩ := tp_filter_l I Z d F T U
  have treeC := flt.tree_l I Z left fs hist tree (hg_strategy_tree_l Z real.1 hist ctl)
  have no : ∀ q, M.IsSetFunctionFromTo I q w Y → ¬ Branch_d F C q := by
    intro q fq branch
    obtain ⟨x,fx,qx⟩ := ZF.fseq_compose_l I Z left.1 fq
    have proj := (left.projection_l I Z fq).mp qx
    obtain ⟨bt,bk⟩ := (flt.branch_l I Z real.1 left fs hist fq proj).mp branch
    exact avoid x (fn0_of_function_l K fx)
      ((cg_follows_gm_l Z turn).mp ((hg_strategy_branch_l Z real.1 hist ctl fx).mp bk)) ⟨q,fq,bt,proj⟩
  obtain ⟨β,r,bt,rank⟩ := gh_ordinal_game_tree_rank Z real th lt et prod fs treeC no
  exact ⟨sf,J,d,U,C,β,r,turn,left,ctl,flt,bt,rank⟩


/-- For each continuous-preimage game, exhibit a tree for the losing
plays of one side, together with a short rank for its restriction. -/
def GhOrdinalRankTest (w R θ : M.Domain) : Prop :=
  ∀ α, M.mem α θ → (∃ a, M.mem a α) → ∀ H P V B G,
    Fseq_space_d I w α H → M.IsFunctionSpace I P w α → Gs_parity_d (M:=M) w V →
    GhTwoSuslin Z w R B → GhOrdinalContinuous w α P R G →
    ∃ b : Bool, ∃ η Y F T σ, M.mem η θ ∧ M.IsCartesianProduct I Y α η ∧
      Fseq_space_d I w Y F ∧ Tree_d F T ∧
      (∀ x, Fn0_d w α x → (Tp_projection_d I w α Y F T x ↔
        if b then ¬ (∃ v, M.mem v B ∧ Rd_entry_d x v G) else ∃ v, M.mem v B ∧ Rd_entry_d x v G)) ∧
      GhShortAvoidance Z b w α θ Y F T H σ

/-- The bound on the counterplay rank costs no extra determinacy.
Both the move alphabet and the witness alphabet may be uncountable. -/
theorem gh_ordinal_scs_games_iff_rank_test (real : Baire_d I w R) (th : Theta I R θ) :
    GhOrdinalSCSGames Z w R θ ↔ GhOrdinalRankTest Z w R θ := by
  classical
  constructor
  · intro games α lt nz H P V B G hist runs clock two cont
    obtain ⟨A,N,pre,neg,posTree,negTree⟩ := gh_ordinal_two_small_trees Z real th runs cont two
    obtain ⟨b,σ,sf,win⟩ := games α lt nz H P V B G hist runs clock two cont
    have xp x (xf : Fn0_d w α x) := (runs x).mpr (fn0_function_l K xf)
    cases b
    · obtain ⟨η,Y,F,T,et,prod,fs,tree,read⟩ := posTree
      refine ⟨false,η,Y,F,T,σ,et,prod,fs,tree,
        fun x xf => (read x xf).trans (pre.2 x (xp x xf)),?_⟩
      apply (gh_short_avoidance_iff Z real th lt et prod fs tree hist false).mpr
      exact ⟨sf,fun x xf follows hit =>
        win x xf follows ((pre.2 x (xp x xf)).mp ((read x xf).mp hit))⟩
    · obtain ⟨η,Y,F,T,et,prod,fs,tree,read⟩ := negTree
      refine ⟨true,η,Y,F,T,σ,et,prod,fs,tree,?_,?_⟩
      · intro x xf
        have p := xp x xf
        exact (read x xf).trans ((neg x).trans ((and_iff_right p).trans (not_congr (pre.2 x p))))
      · apply (gh_short_avoidance_iff Z real th lt et prod fs tree hist true).mpr
        exact ⟨sf,fun x xf follows hit => ((neg x).mp ((read x xf).mp hit)).2
          ((pre.2 x (xp x xf)).mpr (win x xf follows))⟩
  · intro test α lt nz H P V B G hist runs clock two cont
    obtain ⟨b,η,Y,F,T,σ,et,prod,fs,tree,read,cert⟩ :=
      test α lt nz H P V B G hist runs clock two cont
    obtain ⟨sf,avoid⟩ := (gh_short_avoidance_iff Z real th lt et prod fs tree hist b).mp cert
    refine ⟨b,σ,sf,?_⟩
    intro x xf follows
    have no := (not_congr (read x xf)).mp (avoid x xf follows)
    cases b
    · exact no
    · exact Classical.byContradiction no

#print axioms gh_ordinal_game_tree_rank
#print axioms gh_short_avoidance_iff
#print axioms gh_ordinal_scs_games_iff_rank_test
end UltimateL.Intro.RankMarker
