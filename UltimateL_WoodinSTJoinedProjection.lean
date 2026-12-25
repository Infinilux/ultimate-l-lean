import UltimateL_WoodinSTTaggedFilter

/-! The implication of Larson 9.8 consumed in 9.4. We prove global
equality of generic interpretations and the no-II assertion for the
soundness game (not the stronger exact payoff on every local slice).
It suffices for a tree for the literal union, even if that union is
empty. All labels, strategies and filter graphs live in one model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ D H C A f P L B τ E₀ E σ X G Y F Q W J₀ t a b d e j U : M.Domain}

variable (cat : GhSTCatalogue Z w R θ D C E) (sum : GhSTSum Z w D C Q W J₀ t)

include cat sum in
theorem gh_st_sum_realization (X x : M.Domain) :
    (∃ G, GhLarsonFilterOn Q W J₀ X G ∧ GhLarsonValueOn w t G x) ↔
    ∃ A f P L B τ E₀ Y F, GhSTComponent (M:=M) C A f P L B τ E₀ ∧
      GhSTSlice (M:=M) A f X Y ∧ GhLarsonFilterOn P L B Y F ∧ GhLarsonValueOn w τ F x := by
  constructor
  · rintro ⟨G,filter,value⟩
    obtain ⟨d,dg⟩ := filter.2.2.1
    obtain ⟨A,f,P,L,B,τ,E₀,part,a,_,ad⟩ := (sum.condition d).mp (filter.1 d dg)
    obtainₛ Y,slice := ⟪c ∈ A | ∃ e ∈ X, rd_entry0_sat_l(c,e,f)⟫
    obtain ⟨F,filt,tracks⟩ := gh_st_part_restrict Z cat sum part (Y:=Y) slice filter ad dg
    exact ⟨A,f,P,L,B,τ,E₀,Y,F,part,slice,filt,
      (gh_st_part_value Z cat sum part filt.1 tracks x).mpr value⟩
  rintro ⟨A,f,P,L,B,τ,E₀,Y,F,part,slice,filt,value⟩
  obtain ⟨G,filter,tracks⟩ := gh_st_part_extend Z cat sum part slice filt
  exact ⟨G,filter,(gh_st_part_value Z cat sum part filt.1 tracks x).mp value⟩

include cat sum in
theorem gh_st_sum_exact (real : Baire_d J w R) (x : M.Domain) (xf : Fn0_d w w x) :
    M.mem x E ↔ ∃ G, GhLarsonFilterOn Q W J₀ D G ∧ GhLarsonValueOn w t G x := by
  rw [cat.unionEq x ((real.2 x).mpr (fn0_function_l K xf)),gh_st_sum_realization Z cat sum D x]
  constructor
  · rintro ⟨A,f,P,L,B,τ,E₀,part,xe⟩
    obtain ⟨_,_,_,_,_,code⟩ := cat.localCode part
    obtain ⟨F,filter,value⟩ := (code.exact x xf).mp xe
    exact ⟨A,f,P,L,B,τ,E₀,A,F,part,fun a =>
      ⟨fun aa => ⟨aa,(cat.emb part).1.2.2 a aa⟩,And.left⟩,filter,value⟩
  rintro ⟨A,f,P,L,B,τ,E₀,Y,F,part,slice,filter,value⟩
  have ya := Z.1.eq_of_same_members Y A (fun a => (slice a).trans
    ⟨And.left,fun aa => ⟨aa,(cat.emb part).1.2.2 a aa⟩⟩)
  subst Y
  obtain ⟨_,_,_,_,_,code⟩ := cat.localCode part
  exact ⟨A,f,P,L,B,τ,E₀,part,(code.exact x xf).mpr ⟨F,filter,value⟩⟩

include cat sum in
set_option maxHeartbeats 2000000 in
theorem gh_st_sound_join (real : Baire_d J w R) (dc : Dc_d J w)
    (det : GhOrdinalDeterminacy Z w R θ) (od : M.IsOrdinal D) :
    ∃ H O Runs S, GhLarsonStrongCodeOutput Z w D H O Runs S Q W J₀ t E := by
  obtain ⟨H,hist⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨Runs,runs⟩ := ZF.exists_functionSpace Z J w D
  obtainₛ O,os := ⟪i ∈ w | Gm_even_d(w,i)⟫ using J
  have turns : M.MemberSubset O w := fun i io => ((os i).mp io).1
  have parity := (gs_parity_iff_l Z real.1).mpr
    (fun i iw => (os i).trans (and_iff_right iw))
  obtain ⟨S,spec⟩ := gh_larson_sound_payoff_exists Z w Q W J₀ t E Runs
  refine ⟨H,O,Runs,S,od,gh_st_tagged_legal Z cat sum,hist,runs,turns,parity,sum.rows,
    fun p i x dig => ((sum.digit p i x).mp dig).2.1,spec,?_,gh_st_sum_exact Z cat sum real⟩
  apply gh_larson_no_second_of_sound_closed_ranges Z real.1 turns runs spec
  intro s sf
  obtain ⟨X,xd,small,nz,sc,localSound⟩ :=
    gh_st_catalogue_closed_ranges Z real dc det od hist cat sf
  obtain ⟨Hx,hx⟩ := ZF.fseq_space_exists_l J Z real.1 X
  obtain ⟨e,ef,onto⟩ := gh_larson_countable_nonempty_onto Z nz small
  obtain ⟨F,ff,fo⟩ := gh_even_clock_enumeration Z real.1 parity turns (fn0_function_l K ef) onto
  refine ⟨X,Hx,F,xd,hx,gh_st_history_mono Z xd hx hist,ff,fo,?_,?_⟩
  · intro h hh
    obtain ⟨n,nw,hf⟩ := (hx h).mp hh
    exact sc n nw h (fn0_of_function_l K hf)
  intro G x xf filter value
  obtain ⟨A,f,P,L,B,τ,E₀,Y,F',part,slice,filt,val⟩ :=
    (gh_st_sum_realization Z cat sum X x).mp ⟨G,filter,value⟩
  exact (cat.unionEq x ((real.2 x).mpr (fn0_function_l K xf))).mpr
    ⟨A,f,P,L,B,τ,E₀,part,localSound A f P L B τ E₀ part Y slice F' x xf filt val⟩

include cat in
/-- The union of an internally presented disjointly labelled family
of strong codes has an ordinary κ-tree. No selection of a sequence of
winning strategies, external wellfoundedness, or global choice. -/
theorem gh_st_join_projection (real : Baire_d J w R) (dc : Dc_d J w)
    (det : GhOrdinalDeterminacy Z w R θ) (od : M.IsOrdinal D)
    (lt : M.mem D θ) (nz : ∃ a, M.mem a D)
    {κ : M.Domain} (inf : M.IsInfiniteCardinal J w κ) (dk : M.MemberSubset D κ) :
    GhOrdinaryProjection Z w κ E := by
  obtain ⟨Q,W,J₀,t,sum⟩ := gh_st_tagged_sum Z cat
  obtain ⟨_,_,_,_,code⟩ := gh_st_sound_join Z cat sum real dc det od
  refine gh_larson_9_4_of_strong_ordinal_code Z (L:=W) real inf det lt nz dk code.legal
    code.histories code.plays code.parity code.denseRows code.digitBound ?_ ?_ ?_ code.noSecond
  · intro x xf xe
    obtain ⟨G,g,v⟩ := (code.exact x xf).mp xe
    exact ⟨G,(gh_larson_filter_widen dk (fun a => (code.legal a).mpr)
      (P:=Q) (Q:=W) (B:=J₀) (G:=G)).mp g,v⟩
  · exact fun y ys => ((code.payoff y).mp ys).1
  exact fun y ys => ((code.payoff y).mp ys).2

#print axioms gh_st_sum_realization
#print axioms gh_st_sum_exact
#print axioms gh_st_sound_join
#print axioms gh_st_join_projection
end UltimateL.Intro.RankMarker
