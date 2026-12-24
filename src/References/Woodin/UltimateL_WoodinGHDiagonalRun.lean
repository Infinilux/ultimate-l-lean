import UltimateL_WoodinGHDiagonalSameS

/-! From the absence of bad diagonal rank to an actual local run. It is a
single internal DC sequence against the given enumeration of the alphabet;
it is not a claim about the existence of a new full-game strategy. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- A measure-large family of countable local alphabets contains one
coordinate whose literal empty history is outside the attraction ranks. -/
theorem gh_sameS_unranked_empty {w D U κ z H X YSpace V G L q Ar Ops B : M.Domain}
    (input : GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops) (bu : M.mem B U)
    (countable : ∀ d, M.mem d B → ∀ Y, Rd_entry_d d Y V →
      ∃ e, Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y) :
    ∃ d Y W E, M.mem d B ∧ Rd_entry_d d Y V ∧
      GhSliceArenaPositions Z w X Y G L d W ∧ GhSliceArenaEdges (M:=M) w Ar Ops W Y E ∧
      ∃ A : GhSafetySolution (M:=M) W Y E, ∃ o s e, M.mem o w ∧
        (∀ x, ¬ M.mem x o) ∧ KPair_d M s o o ∧ M.mem s W ∧
        (¬ ∃ i, Rd_entry_d s i A.D) ∧ Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y := by
  obtain ⟨C,S,R,T,chart,atlas,noBad⟩ := gh_sameS_no_bad_diagonal Z input
  obtain ⟨o,empty,ow⟩ := input.omega.1.1
  have ff := fn0_of_function_l K (ds_empty_fun_l J (X:=H) empty)
  have af := fn0_of_function_l K (ds_empty_fun_l J (X:=X) empty)
  have di : GhSliceDistinctWord (M:=M) o q := by
    rintro i j f g a ⟨p,_,po⟩
    exact (empty p po).elim
  have law : ∀ i f a, Rd_entry_d i f o → Rd_entry_d i a o → Rd_entry_d f a q := by
    rintro i f a ⟨p,_,po⟩
    exact (empty p po).elim
  obtain ⟨c,sh⟩ := gh_slice_candidate_code_exists Z ow ow ff af di law
  have cc := (chart.candidates c).mpr ⟨o,o,o,o,sh⟩
  have dd d (db : M.mem d B) := input.ultra.1.base_l.bounds B bu d db
  have hit : ∃ d, M.mem d B ∧ ¬ ∃ i, GhDiagonalPointRank (M:=M) S R c d i := by
    apply Classical.byContradiction
    intro no
    apply noBad c cc
    exact ⟨B,bu,fun d db => ⟨dd d db,Classical.byContradiction fun e => no ⟨d,db,e⟩⟩⟩
  obtain ⟨d,db,unranked⟩ := hit
  obtain ⟨Y,W,E,R',T',dY,dr,dt,wp,ep,r,t⟩ := atlas.row d (dd d db)
  obtain ⟨A,eR,_⟩ := gh_slice_canonical_game Z (input.ordinalAlphabet d Y dY)
    (input.nonemptyAlphabet d Y dY) r t
  obtain ⟨s,s0⟩ := J.total o o
  obtain ⟨p,ps⟩ := J.total c d
  have native : GhSliceNativeGraph (M:=M) o o o d o := by
    intro x
    refine iff_of_false (empty x) ?_
    rintro ⟨_,_,_,i,io,_⟩
    exact empty i io
  have sr := (chart.read c cc d (dd d db) p s ps).mpr ⟨o,o,o,o,o,sh,native,s0⟩
  have fin := ZF.finite_empty_l J Z input.omega empty
  have pos : GhSlicePosition Z w X Y G L d s := by
    refine ⟨o,ow,o,s0,fin,fun p pp => (empty p pp).elim,?_,?_,fun i io => (empty i io).elim⟩
    · rintro x a b ⟨p,_,po⟩
      exact (empty p po).elim
    · rintro x y a ⟨p,_,po⟩
      exact (empty p po).elim
  obtain ⟨e,ef,onto⟩ := countable d db Y dY
  exact ⟨d,Y,W,E,db,dY,wp,ep,A,o,s,e,ow,empty,s0,(wp s).mpr pos,
    fun ⟨i,si⟩ => unranked ⟨i,p,s,R',ps,sr,dr,eR ▸ si⟩,ef,onto⟩

private set_predicate GhSliceUnrankedIn / ghSliceUnrankedIn_m (W R s) in M :=
  ⟪s ∈ W ∧ ¬ ∃ i, rd_entry0_sat_l(s,i,R)⟫

private set_predicate GhSliceFollowArena / ghSliceFollowArena_m (e E s t) in M :=
  ⟪∃ n h a, kpair0_sat_l(s,n,h) ∧ rd_entry0_sat_l(n,a,e) ∧ GhSafetyEdge(E,s,a,t)⟫

private set_predicate GhSliceRunIndex / ghSliceRunIndex_m (F n) in M :=
  ⟪∀ s, rd_entry0_sat_l(n,s,F) → ∃ h, kpair0_sat_l(s,n,h)⟫

structure GhSliceUnrankedRun (w W Ar Ops e F : M.Domain) : Prop where
  function : Fn0_d w W F
  index : ∀ n s, Rd_entry_d n s F → ∃ h, KPair_d M s n h
  step : ∀ n m s t, M.SuccessorOf m n → Rd_entry_d n s F → Rd_entry_d m t F →
    ∃ a, Rd_entry_d n a e ∧ GhSliceDeadlineEdge (M:=M) w Ar Ops s a t

theorem gh_slice_unranked_run {w X Y G L d W E Ar Ops o s e : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (ef : Fn0_d w Y e)
    (wp : GhSliceArenaPositions Z w X Y G L d W) (ep : GhSliceArenaEdges (M:=M) w Ar Ops W Y E)
    (A : GhSafetySolution (M:=M) W Y E) (empty : ∀ x, ¬ M.mem x o) (s0 : KPair_d M s o o)
    (sw : M.mem s W) (safe : ¬ ∃ i, Rd_entry_d s i A.D) :
    ∃ F, GhSliceUnrankedRun (M:=M) w W Ar Ops e F := by
  let R := A.D
  obtainₛ V,mem := ⟪u ∈ W | ¬ ∃ i, rd_entry0_sat_l(u,i,R)⟫
  obtainₛ T,_tr,read := ⟪u,v ∈ V | GhSliceFollowArena(e,E,u,v)⟫ using J
  have next u (uv : M.mem u V) : ∃ v, M.mem v V ∧ Rd_entry_d u v T := by
    obtain ⟨uw,safe'⟩ := (mem u).mp uv
    obtain ⟨n,nw,h,pr,_⟩ := (wp u).mp uw
    obtain ⟨a,ay,na⟩ := ef.2.1 n nw
    obtain ⟨v,vw,edge,un⟩ := A.live u uw safe' a ay
    have vv := (mem v).mpr ⟨vw,un⟩
    exact ⟨v,vv,(read u v).mpr ⟨uv,vv,n,h,a,pr,na,edge⟩⟩
  obtain ⟨F,ff,first,adj⟩ := dc V T s ((mem s).mpr ⟨sw,safe⟩) next
  have fw : M.IsSetFunctionFromTo J F w W := ⟨ff.1,ff.2.1,fun n nw => by
    obtain ⟨u,uv,nu⟩ := ff.2.2 n nw
    exact ⟨u,((mem u).mp uv).1,nu⟩⟩
  have step i j u v (sub : M.SuccessorOf j i) (iu : Rd_entry_d i u F) (jv : Rd_entry_d j v F) :
      ∃ l h a, KPair_d M u l h ∧ Rd_entry_d l a e ∧ GhSliceDeadlineEdge (M:=M) w Ar Ops u a v := by
    obtain ⟨_,_,l,h,a,pair,la,edge⟩ := (read u v).mp (adj i j u v sub iu jv)
    exact ⟨l,h,a,pair,la,((gh_slice_arena_edge_iff Z ep).mp edge).2.2.2⟩
  have index : ∀ n, M.mem n w → GhSliceRunIndex (M:=M) F n := by
    apply hw.induction (fun n => GhSliceRunIndex (M:=M) F n)
    · obtainₛ Q,qr := ⟪n ∈ w | GhSliceRunIndex(F,n)⟫
      exact ⟨Q,qr⟩
    · intro n nz u nu
      have eo := Z.1.eq_of_same_members n o (fun p => iff_of_false (nz p) (empty p))
      subst n
      have eq := ff.1.2 o s u (first o empty) nu
      exact ⟨o,eq ▸ s0⟩
    · intro i iw ih j succ v jv
      obtain ⟨u,_,iu⟩ := ff.2.2 i iw
      obtain ⟨h,pr⟩ := ih u iu
      obtain ⟨l,r,a,pr',la,edge⟩ := step i j u v succ iu jv
      obtain ⟨l',_,j',_,g,k,pr'',pv,suc',_⟩ := edge
      have eql := (J.injective pr pr'').1
      subst l'
      have eqj : j'=j := suc'.eq Z.1 succ
      exact ⟨k,eqj ▸ pv⟩
  refine ⟨F,fn0_of_function_l K fw,fun n u nu => index n (fw.input_mem_of_pairMember nu) u nu,?_⟩
  intro n m u v succ nu mv
  obtain ⟨h,pair⟩ := index n (fw.input_mem_of_pairMember nu) u nu
  obtain ⟨l,r,a,pair',la,edge⟩ := step n m u v succ nu mv
  have eq := (J.injective pair' pair).1
  exact ⟨a,eq ▸ la,edge⟩

#print axioms gh_sameS_unranked_empty
#print axioms gh_slice_unranked_run
end UltimateL.Intro.RankMarker
