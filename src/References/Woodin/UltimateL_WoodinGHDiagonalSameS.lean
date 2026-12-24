import UltimateL_WoodinGHDiagonalAtlas

/-! The same-N diagonal descent. The input is the actual ordinal-
address quotient of the local codes, not a lower-rank candidate oracle. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhSliceAddressSupported (_D U V f : M.Domain) : Prop :=
  ∃ B, M.mem B U ∧ ∀ d, M.mem d B →
    ∃ Y x, Rd_entry_d d Y V ∧ Rd_entry_d d x f ∧ M.mem x Y

/-- The exact facts expected of the address-function quotient of the
local codes. The arity and operation tables are arbitrary internally
countable schedules in the single ambient model. -/
structure GhSameSDiagonalInput (w D U κ z H X YSpace V G L q Ar Ops : M.Domain) : Prop where
  omega : M.IsOmega w
  dc : Dc_d J w
  ultra : FilterZF.Maximal_d (ℳ:=M) D U
  complete : FilterZF.Cc_d w D U
  defaultLetter : M.mem z κ
  alphabets : Fn0_d D YSpace V
  ordinalAlphabet : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y
  nonemptyAlphabet : ∀ d Y, Rd_entry_d d Y V → ∃ a, M.mem a Y
  alphabetBound : ∀ d Y, Rd_entry_d d Y V → M.MemberSubset Y κ
  reps : ∀ f, M.mem f H → Fn0_d D κ f
  supported : ∀ f, M.mem f H → GhSliceAddressSupported (M:=M) D U V f
  admitRep : ∀ f, Fn0_d D κ f → GhSliceAddressSupported (M:=M) D U V f → M.mem f H
  quotient : M.IsSetFunctionFromTo J q H X
  onto : M.IsSetSurjectiveOnto J q H X
  kernel : ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q → (a=b ↔ Rp_eq_d κ U f g)
  atomic : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
    (GhSliceGlobalRel (M:=M) G k a b ↔ ∃ B, M.mem B U ∧
      ∀ d, M.mem d B → ∃ x y, Rd_entry_d d x f ∧ Rd_entry_d d y g ∧
        GhSliceLocalRel (M:=M) L d k x y)
  arities : Fn0_d w w Ar
  operations : M.IsSetFunction J Ops
  singleOperation : ∀ k O, Rd_entry_d k O Ops → M.IsSetFunction J O
  totalOperation : ∀ k, M.mem k w → ∀ j, M.mem j w → Rd_entry_d k j Ar →
    ∀ t, Fn0_d j X t → ∃ O a, Rd_entry_d k O Ops ∧ Rd_entry_d t a O ∧ M.mem a X

structure GhSameSCandidateChart (w H X q D C S : M.Domain) : Prop where
  candidates : ∀ s, M.mem s C ↔ GhSliceCandidate (M:=M) w H X q s
  states : M.IsSetFunction J S
  read : ∀ s, M.mem s C → ∀ d, M.mem d D → ∀ p t, KPair_d M p s d →
    (Rd_entry_d p t S ↔ GhSliceNativeState (M:=M) w H X q s d t)

structure GhSameSRankedSource (w X G L Ar Ops V S R T s d : M.Domain) where
  alphabet : M.Domain
  states : M.Domain
  edges : M.Domain
  ranks : M.Domain
  moves : M.Domain
  pair : M.Domain
  source : M.Domain
  letter : M.Domain
  alphabetRead : Rd_entry_d d alphabet V
  rankRead : Rd_entry_d d ranks R
  moveRead : Rd_entry_d d moves T
  positions : GhSliceArenaPositions Z w X alphabet G L d states
  legalEdges : GhSliceArenaEdges (M:=M) w Ar Ops states alphabet edges
  canonicalRank : GhSafetyCanonical (M:=M) states alphabet edges ranks
  canonicalMoves : GhSliceCanonicalMoves (M:=M) states alphabet edges ranks moves
  inputPair : KPair_d M pair s d
  inputRead : Rd_entry_d pair source S
  sourceLegal : M.mem source states
  challenge : Rd_entry_d source letter moves
  letterLegal : M.mem letter alphabet

theorem gh_sameS_ranked_source {w X G L Ar Ops D V S R T s d i : M.Domain}
    (atlas : GhSliceAtlasCharts Z w X G L Ar Ops D V R T) (dd : M.mem d D)
    (ri : GhDiagonalPointRank (M:=M) S R s d i) :
    Nonempty (GhSameSRankedSource Z w X G L Ar Ops V S R T s d) := by
  obtain ⟨Y,W,E,R',T',dY,dr,dt,wp,ep,r,t⟩ := atlas.row d dd
  obtain ⟨p,u,R'',pr,pu,dr',ui⟩ := ri
  have eq := atlas.rankChart.2 d R'' R' dr' dr
  have least := (gh_safety_canonical_entry Z r).mp (eq ▸ ui)
  obtain ⟨δ,V',P,dta,hip⟩ := least.1
  have uw := (dta.2.1 u i hip).1
  obtain ⟨a,ay,ua⟩ := t.1.2.1 u uw
  exact ⟨⟨Y,W,E,R',T',p,u,a,dY,dr,dt,wp,ep,r,t,pr,pu,uw,ua,ay⟩⟩

theorem gh_sameS_challenge_rep {w D U κ z H X YSpace V G L q Ar Ops S R T s : M.Domain}
    (input : GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops)
    (atlas : GhSliceAtlasCharts Z w X G L Ar Ops D V R T)
    (sf : M.IsSetFunction J S) (bad : GhDiagonalBad (M:=M) D U S R s) :
    ∃ c, M.mem c H ∧ GhDiagonalRankGraph (M:=M) D κ S T z s c := by
  have lim d (dd : M.mem d D) a (ad : GhDiagonalPointRank (M:=M) S T s d a) : M.mem a κ := by
    obtain ⟨Y,_,_,_,T',dY,_,dt,_,_,_,move⟩ := atlas.row d dd
    obtain ⟨_,u,T'',_,_,dt',ua⟩ := ad
    have e := atlas.moveChart.2 d T'' T' dt' dt
    exact input.alphabetBound d Y dY a ((move.1.bound_l (e ▸ ua)).2)
  obtain ⟨c,cf⟩ := gh_diagonal_rank_graph_exists Z input.defaultLetter lim
    (fun _ _ _ _ i j => gh_diagonal_point_rank_unique Z sf atlas.moveChart atlas.moveFunction i j)
  obtain ⟨B,bu,ranked⟩ := bad
  refine ⟨c,input.admitRep c cf.1 ⟨B,bu,fun d db => ?_⟩,cf⟩
  obtain ⟨dd,i,di⟩ := ranked d db
  obtain ⟨u⟩ := gh_sameS_ranked_source Z atlas dd di
  have hit : GhDiagonalPointRank (M:=M) S T s d u.letter :=
    ⟨u.pair,u.source,u.moves,u.inputPair,u.inputRead,u.moveRead,u.challenge⟩
  have value := (cf.2 d dd u.letter (lim d dd u.letter hit)).mpr (.inl hit)
  exact ⟨u.alphabet,u.letter,u.alphabetRead,value,u.letterLegal⟩

theorem gh_sameS_arena_answer {w D U κ z H X YSpace V G L q Ar Ops C S R T s : M.Domain}
    (input : GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops)
    (atlas : GhSliceAtlasCharts Z w X G L Ar Ops D V R T)
    (chart : GhSameSCandidateChart Z w H X q D C S)
    (sc : M.mem s C) (bad : GhDiagonalBad (M:=M) D U S R s) :
    ∃ t, M.mem t C ∧ ∃ B, M.mem B U ∧
      ∀ d, M.mem d B → Nonempty (GhSliceArenaAnswer (M:=M) S R s t d) := by
  let hw := input.omega
  let base := input.ultra.1.base_l
  obtain ⟨l,m₀,F₀,A₀,shape⟩ := (chart.candidates s).mp sc
  have lw := shape.1
  have m₀w := shape.2.1
  have f₀ := shape.2.2.2.1
  have a₀ := shape.2.2.2.2.1
  have di := shape.2.2.2.2.2.1
  have commute := shape.2.2.2.2.2.2
  obtain ⟨n,next,nw⟩ := hw.1.2 l lw
  obtain ⟨Ac,ac,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K input.arities) nw
  obtain ⟨Old,_,oldRange⟩ := gh_slice_finite_range Z hw m₀w a₀
  have old' b : M.mem b Old ↔ ∃ i, M.mem i m₀ ∧ Rd_entry_d i b A₀ :=
    (oldRange b).trans ⟨And.right,fun ⟨i,im,ib⟩ => ⟨(a₀.bound_l ib).2,i,im,ib⟩⟩
  have oldX b (bo : M.mem b Old) := ((oldRange b).mp bo).1
  obtain ⟨c,cH,cf⟩ := gh_sameS_challenge_rep Z input atlas chart.states bad
  obtain ⟨a,_,ca⟩ := input.quotient.2.2 c cH
  have total k (kn : M.mem k n) j (jw : M.mem j w) (kj : Rd_entry_d k j Ac)
      t (tf : Fn0_d j Old t) : ∃ O b, Rd_entry_d k O Ops ∧ Rd_entry_d t b O ∧ M.mem b X := by
    have func := fn0_function_l K tf
    have into : M.IsSetFunctionFromTo J t j X :=
      ⟨func.1,func.2.1,fun i ij => (func.2.2 i ij).imp fun b hb => ⟨oldX b hb.1,hb.2⟩⟩
    exact input.totalOperation k (hw.transitive K n nw k kn) j jw ((cut.2 k j).mp kj).2 t
      (fn0_of_function_l K into)
  obtain ⟨m,F,A,B,mw,ff,af,newDi,sz,subF,subA,newComm,bu,reply⟩ :=
    gh_slice_reply_after_deadlines Z hw input.ultra nw m₀w f₀ a₀ input.quotient input.onto commute di
      input.reps input.alphabets input.kernel input.supported
      (fun k kn => input.atomic k (hw.transitive K n nw k kn)) ca old'
      (fn0_of_function_l K ac) input.operations input.singleOperation total
  obtain ⟨t,tsh⟩ := gh_slice_candidate_code_exists Z nw mw ff af newDi newComm (q:=q) (w:=w)
  have tc := (chart.candidates t).mpr ⟨n,m,F,A,tsh⟩
  obtain ⟨E,eu,prior⟩ := bad
  obtain ⟨P,pu,pB,pE⟩ := base.meet B E bu eu
  refine ⟨t,tc,P,pu,fun d dp => ?_⟩
  obtain ⟨dd,i,di⟩ := prior d (pE d dp)
  obtain ⟨oldp⟩ := gh_sameS_ranked_source Z atlas dd di
  obtain ⟨l',m',F',A',h₀,sh',hgraph,src⟩ :=
    (chart.read s sc d dd oldp.pair oldp.source oldp.inputPair).mp oldp.inputRead
  have sameShape := gh_slice_candidate_shape_unique Z shape sh'
  obtain ⟨el,em,eF,eA⟩ := sameShape
  subst l' m' F' A'
  obtain ⟨Y,h,dY,ok,graph,ext',covers,deadline⟩ := reply d (pB d dp)
  have eY := (fn0_function_l K input.alphabets).1.2 d Y oldp.alphabet dY oldp.alphabetRead
  subst Y
  have gn : GhSliceNativeGraph (M:=M) m F A d h := by
    intro r
    constructor
    · intro rh
      obtain ⟨x,b,pr⟩ := ok.function.1 r rh
      exact ⟨x,b,pr,(graph x b).mp ⟨r,pr,rh⟩⟩
    · rintro ⟨x,b,pr,pair⟩
      obtain ⟨u,pu,uh⟩ := (graph x b).mpr pair
      exact J.unique pu pr ▸ uh
  obtain ⟨v,vh⟩ := J.total n h
  obtain ⟨p,pair⟩ := J.total t d
  have pv := (chart.read t tc d dd p v pair).mpr ⟨n,m,F,A,h,tsh,gn,vh⟩
  have fin := gh_slice_native_graph_finite Z hw mw dd ff af input.reps gn
  have vW := (oldp.positions v).mpr (gh_slice_position_intro Z nw vh fin ok)
  have rankCh : GhDiagonalPointRank (M:=M) S T s d oldp.letter :=
    ⟨oldp.pair,oldp.source,oldp.moves,oldp.inputPair,oldp.inputRead,oldp.moveRead,oldp.challenge⟩
  have dc : Rd_entry_d d oldp.letter c := (cf.2 d dd oldp.letter
    (input.alphabetBound d oldp.alphabet oldp.alphabetRead oldp.letter oldp.letterLegal)).mpr (.inl rankCh)
  obtain ⟨hrel,hread⟩ := gh_slice_native_graph_info Z hgraph
  have oldr := gh_slice_graph_old_range dd f₀ input.reps hread old'
  have dl p b (job : GhSliceDeadlineJob (M:=M) w n Old Ar p)
      (out : GhSliceDeadlineValue (M:=M) Ops p b) : ∃ x, Rd_entry_d x b h := by
    obtain ⟨k,kn,j,jw,u,pk,kj,uf⟩ := job
    exact deadline p b ⟨k,kn,j,jw,u,pk,(cut.2 k j).mpr ⟨kn,kj⟩,uf⟩ out
  have edge := (gh_slice_arena_edge_iff Z oldp.legalEdges).mpr
    ⟨oldp.sourceLegal,oldp.letterLegal,vW,gh_slice_deadline_edge_of_reply Z lw nw next src vh
      hrel hread ext' oldr (fn0_function_l K cf.1).1 dc covers dl⟩
  obtain ⟨S,eR,eT⟩ := gh_slice_canonical_game Z (input.ordinalAlphabet d _ oldp.alphabetRead)
    (input.nonemptyAlphabet d _ oldp.alphabetRead) oldp.canonicalRank oldp.canonicalMoves
  exact ⟨⟨oldp.states,oldp.alphabet,oldp.edges,S,oldp.source,v,oldp.letter,
    ⟨oldp.pair,oldp.inputPair,oldp.inputRead⟩,⟨p,pair,pv⟩,
    eR.symm ▸ oldp.rankRead,eT.symm ▸ oldp.challenge,vW,edge⟩⟩

/-- There is no starting diagonal state with a filter-large rank.
The finite successor and its strict rank descent are theorems; no
hypothesis asserts them. The bundled hypothesis concerns only the
actual address quotient and the actual operation schedule. -/
theorem gh_sameS_no_bad_diagonal {w D U κ z H X YSpace V G L q Ar Ops : M.Domain}
    (input : GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops) :
    ∃ C S R T, GhSameSCandidateChart Z w H X q D C S ∧ GhSliceAtlasCharts Z w X G L Ar Ops D V R T ∧
      ∀ s, M.mem s C → ¬ GhDiagonalBad (M:=M) D U S R s := by
  obtain ⟨C,S,cs,sf,sread⟩ := gh_slice_candidate_table Z input.omega input.reps (X:=X) (q:=q)
  have chart : GhSameSCandidateChart Z w H X q D C S := ⟨cs,sf,sread⟩
  obtain ⟨R,T,atlas⟩ := gh_slice_atlas_charts_exists Z (w:=w) (X:=X) (G:=G) (L:=L)
    (Ar:=Ar) (Ops:=Ops) input.alphabets input.ordinalAlphabet input.nonemptyAlphabet
  obtain ⟨θ,b,_,bθ,bound⟩ := gh_slice_rank_bound_exists Z atlas.rankOrdinal
  exact ⟨C,S,R,T,chart,atlas,gh_diagonal_no_bad_of_arena_answers Z input.omega input.dc
    input.complete input.ultra.1.base_l bθ sf atlas.rankChart atlas.rankFunction bound
    (fun _ sc bad => gh_sameS_arena_answer Z input atlas chart sc bad)⟩

#print axioms gh_sameS_challenge_rep
#print axioms gh_sameS_arena_answer
#print axioms gh_sameS_no_bad_diagonal
end UltimateL.Intro.RankMarker
