import RouteCJoined
import RouteBFixedCut
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.HODSeat.RouteB UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxRecDepth 7000 in
set_option maxHeartbeats 2300000 in
theorem clopen_marked_payload {w R f g x A S U β b P α rk ζ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (xr : M.mem x R) (lev : Ja_d S β U) (co : M.IsCofinalOrdinalSequence J b w β)
    (rw : RankedWadge (D:=M) w R P α rk) (cut : FirstOmitted U P rk ζ)
    (oz : M.IsOrdinal ζ) :
    ∃ E, M.MemberSubset E R ∧ GhNativeDecoderData w R f g x E decode ∧
      ∀ C,Rd_entry_d C ζ rk → WadgeRed w R E C := by
  obtain ⟨bf,bc⟩ := cofinal_function Z co
  obtain ⟨e,Q,F₀,H,T,L,empty,ew,qf,zero,mark,typed,hread,tt,iso,fix,sready,root'⟩ :=
    realized_moving_zero Z real idx dc ar seed sU ready root xr lev bf bc
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev ut sU ready
  have wb := gh_native_ready_above_omega Z real seed lev ut sU ready
  have wU := ((ord w).mp wb).1
  have cross := limit_cross_values_of_native Z lim.1 ut sU (fun i h=>((ord i).mp h).1) ready.2.1
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed;exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rU := ut S sU R rS
  obtain ⟨b₀,bw,fresh⟩ := fresh_anchor_tag Z real.1 ew idx
  obtain ⟨E,N,er,nf,no,anchor,raw⟩ :=
    clopen_fixed_anchor_map Z real idx empty ew bw fresh qf zero mark typed hread
  obtain ⟨D,df,dsub,ds⟩ := choose_column_rows Z real dc
    (first_digit_rows_in_level Z real idx lim seed.transitive lev rU wb wU cross empty ew bw qf er)
  have sub : M.MemberSubset E R := fun c h=>((er c).mp h).1
  have upper C (cζ : Rd_entry_d C ζ rk) : WadgeRed w R E C := by
    apply reduce_first_digit_paste Z real dc empty ew df ?_ (fun i B c cr h iB => ds i B iB c cr h)
    intro i B iB
    have bp := (rw.1 B).mpr (dsub i B iB)
    obtain ⟨γ,ga,bγ⟩ := rw.2.2.1.2.1 B bp
    obtain ⟨cp,za⟩ := rw.2.2.1.bound_l cζ
    have low := rank_in_first_cut Z real seed lim lev sU ready rw cut oz (df.output_mem_of_pairMember iB) bp bγ
    exact ((rw.2.2.2.2 B bp C cp γ ga ζ za bγ cζ).mpr low).1
  let rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtainₛ P',prel,pr := ⟪a,b ∈ R | ∃ c,GhCodePair(w,f,g,a,b,c) ∧ c ∈ E⟫ using J
  have native a b u v (au : Rd_entry_d a u N) (bv : Rd_entry_d b v N) :
      Rd_entry_d a b P' ↔ M.mem u v := by
    have ar' := nf.input_mem_of_pairMember au
    have br := nf.input_mem_of_pairMember bv
    constructor
    · intro ab
      obtain ⟨_,_,c,cc,ce⟩ := (pr a b).mp ab
      exact (raw a b c u v cc au bv).mp ce
    · intro uv
      obtain ⟨c,cc⟩ := gh_codePair_exists Z real.1 idx (rf a ar') (rf b br)
      exact (pr a b).mpr ⟨ar',br,c,cc,(raw a b c u v cc au bv).mpr uv⟩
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
  exact ⟨E,sub,⟨P',T,F',A,S,wc,pr,edge,lit,ar,seed,sready,root'⟩,upper⟩

#print axioms clopen_marked_payload
end UltimateL.RouteA
