import RouteAMovingPayload
import RouteAJoinedNames
import RouteARankUnion
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
theorem cofinal_function {w β b : M.Domain} (co : M.IsCofinalOrdinalSequence J b w β) :
    M.IsSetFunctionFromTo J b w β ∧ ∀a,M.mem a β → ∃ i c,M.mem i w ∧ Rd_entry_d i c b ∧ M.mem a c := by
  have dom := co.2.1.1.1
  refine ⟨⟨dom.2.1,dom.2.2,?_⟩,?_⟩
  · intro i iw;obtain ⟨c,ic⟩ := (dom.2.2 i).mp iw;exact ⟨c,co.2.2.2 i iw c ic,ic⟩
  · intro a ab
    obtain ⟨V,vr,uv⟩ := co.2.2.1.2.2
    obtain ⟨c,cv,ac⟩ := (uv a).mp ab
    obtain ⟨i,ic⟩ := (vr c).mp cv
    exact ⟨i,c,(dom.2.2 i).mpr ⟨c,ic⟩,ic,ac⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2300000 in
theorem local_marked_payload {w R f g x A S U β b P α rk ζ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (xr : M.mem x R) (lev : Ja_d S β U) (co : M.IsCofinalOrdinalSequence J b w β)
    (rw : RankedWadge (D:=M) w R P α rk) (cut : FirstOmitted U P rk ζ)
    (zl : M.IsLimitOrdinal ζ) (cf : ¬M.IsCofinality J w ζ) :
    ∃ E, M.mem E U ∧ M.MemberSubset E R ∧ GhNativeDecoderData w R f g x E decode := by
  obtain ⟨bf,bc⟩ := cofinal_function Z co
  obtain ⟨e,Q,F₀,H,T,L,ew,qf,zero,mark,typed,hread,tt,iso,fix,sready,root'⟩ :=
    realized_moving Z real idx dc ar seed sU ready root xr lev bf bc
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev ut sU ready
  have wb := gh_native_ready_above_omega Z real seed lev ut sU ready
  have wU := ((ord w).mp wb).1
  have cross := limit_cross_values_of_native Z lim.1 ut sU (fun i h=>((ord i).mp h).1) ready.2.1
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed;exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rU := ut S sU R rS
  obtain ⟨D,df,dsub,blocks⟩ := block_sequence Z real idx lim seed.transitive lev rU wb wU cross ew qf
  obtain ⟨V,vU,rows⟩ := common_table Z real seed lim lev sU ready rw cut zl cf df dsub
  obtain ⟨E,eU,er⟩ := packed_union_in_level Z real idx dc lim seed.transitive lev rU wU vU df rows
  have sub : M.MemberSubset E R := fun c h=>((er c).mp h).1
  obtain ⟨N,nf,no,anchor,raw⟩ := joined_names Z real idx ew qf zero mark typed hread
  let rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtainₛ P',prel,pr := ⟪a,b ∈ R | ∃ c,GhCodePair(w,f,g,a,b,c) ∧ c ∈ E⟫ using J
  have native a b u v (au : Rd_entry_d a u N) (bv : Rd_entry_d b v N) :
      Rd_entry_d a b P' ↔ M.mem u v := by
    have ar' := nf.input_mem_of_pairMember au
    have br := nf.input_mem_of_pairMember bv
    constructor
    · intro ab
      obtain ⟨_,_,c,cc,ce⟩ := (pr a b).mp ab
      exact (raw a b c u v cc au bv).mp ((blocks c).mp ((er c).mp ce).2).2
    · intro uv
      obtain ⟨c,cc⟩ := gh_codePair_exists Z real.1 idx (rf a ar') (rf b br)
      have cr := (real.2 c).mpr (fn0_function_l K cc.1)
      exact (pr a b).mpr ⟨ar',br,c,cc,(er c).mpr ⟨cr,(blocks c).mpr ⟨cr,(raw a b c u v cc au bv).mpr uv⟩⟩⟩
  have cmp := iso.bijection_l K
  obtainₛ F',fn',fr := ⟪L ∘ N⟫ via nf,cmp.1.1
  have fo : M.IsSetSurjectiveOnto J F' R T := by
    intro y yt
    obtain ⟨z,zh,zy⟩ := cmp.2 y yt
    obtain ⟨a,ar',az⟩ := no z zh
    exact ⟨a,ar',(fr a y).mpr ⟨ar',z,az,zy⟩⟩
  have edge a b u v (au : Rd_entry_d a u F') (bv : Rd_entry_d b v F') : Rd_entry_d a b P' ↔ M.mem u v := by
    obtain ⟨_,y,ay,yu⟩ := (fr a u).mp au
    obtain ⟨_,z,bz,zv⟩ := (fr b v).mp bv
    exact (native a b y z ay bz).trans (iso.member _ _ _ _ yu zv)
  have wc : Wc_map_d R P' T F' := by
    refine ⟨tt,fn0_of_function_l K fn',fo,?_⟩
    intro b _ y _ by' x' xt
    constructor
    · intro xy;obtain ⟨a,ar',ax⟩ := fo x' xt;exact ⟨a,ar',(edge a b x' y ax by').mpr xy,ax⟩
    · rintro ⟨a,_,ab,ax⟩;exact (edge a b x' y ax by').mp ab
  have lit : GhLiteralAnchors (M:=M) w R f g F' := by
    intro y a yr ya
    have ay := anchor y a yr ya
    exact (fr a y).mpr ⟨nf.input_mem_of_pairMember ay,y,ay,fix y yr⟩
  exact ⟨E,eU,sub,P',T,F',A,S,wc,pr,edge,lit,ar,seed,sready,root'⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1300000 in
theorem marked_minimum_excludes_uncountable_wadge_cut {w R f g x A S U β b P α rk ζ E I P₀ F₀ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (xr : M.mem x R) (lev : Ja_d S β U) (co : M.IsCofinalOrdinalSequence J b w β)
    (rw : RankedWadge (D:=M) w R P α rk) (cut : FirstOmitted U P rk ζ)
    (zl : M.IsLimitOrdinal ζ) (cf : ¬M.IsCofinality J w ζ)
    (finite : Fseq_space_d J w w I) (er : M.MemberSubset E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ M.mem a R ∧ M.mem b R ∧ ∃ c,GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ M.mem u v))
    (anchor : GhLiteralAnchors (M:=M) w R f g F₀) : False := by
  obtain ⟨B,bU,br,data⟩ := local_marked_payload Z real idx dc ar seed sU ready root xr lev co rw cut zl cf
  have hit : GhFixedGoal (M:=M) x f g B R :=
    gh_trace_of_native_decoder_data Z real dc idx xr br decode decode_closed data
  exact (gh_fixed_min_excludes_local_solution Z real dc idx finite xr er least seed sU ready wf read edge anchor) ⟨B,bU,br,hit⟩
theorem marked_minimum_first_omitted_has_cofinality_omega {w R f g x A S U β P α rk ζ E I P₀ F₀ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (xr : M.mem x R) (lev : Ja_d S β U)
    (rw : RankedWadge (D:=M) w R P α rk) (cut : FirstOmitted U P rk ζ)
    (zl : M.IsLimitOrdinal ζ)
    (finite : Fseq_space_d J w w I) (er : M.MemberSubset E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ M.mem a R ∧ M.mem b R ∧ ∃ c,GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ M.mem u v))
    (anchor : GhLiteralAnchors (M:=M) w R f g F₀) : M.IsCofinality J w ζ := by
  have hβ := gh_fixed_min_native_cof_omega Z real dc idx finite xr er least seed ar lev sU ready root wf read edge anchor
  obtain ⟨b,co⟩ := hβ.2.1
  apply Classical.byContradiction
  intro cf
  exact marked_minimum_excludes_uncountable_wadge_cut Z real idx dc ar seed sU ready root xr lev co rw cut zl cf finite er least wf read edge anchor
#print axioms marked_minimum_first_omitted_has_cofinality_omega

#print axioms local_marked_payload
#print axioms marked_minimum_excludes_uncountable_wadge_cut
end UltimateL.RouteA
