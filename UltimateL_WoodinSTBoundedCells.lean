import UltimateL_WoodinSTRegularCut

/-! The cell-table part of the 10.2 argument, for the actual trace.
The cell index is a position in its own small row. Every row is an
internal object below δ, and both fields of the pair test are given
by functions in the original model. This does not assert the low
product bound of 10.4 or the production of simultaneous strong codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R δ S A T E G N F q : M.Domain}

set_option maxHeartbeats 2200000 in
theorem gh_st_regular_table (hw : M.IsOmega w) (cf : M.IsCofinality J δ δ)
    (wd : M.mem w δ) (rows : GhSTLowerRows Z R δ S A) (first : GhSTFirstHits Z R δ S) :
    ∃ c P V, GhSTCellTable Z R δ S w c P V := by
  have od := cf.1.1
  obtain ⟨T,E,N,F,q,row,hit⟩ := first
  obtain ⟨G,wf,read,sem,_⟩ := gh_infinitary_boolean_prune Z (R:=R) (N:=N) (F:=F)
    od row.graph.nodes row.graph.wf
  obtain ⟨h,single,each,fresh⟩ := gh_st_regular_cut Z cf row hit wf read sem
  have labels a s (_ : M.mem a T) (as' : Rd_entry_d a s F) : M.mem s S := by
    obtain ⟨t,pr,tb⟩ := as'
    obtain ⟨_,_,_,ss,pr'⟩ := row.graph.labels t tb
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ss
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨c,_,tag,tags⟩ := rows.2 w wd ⟨z,zw⟩
  obtain ⟨P,pf,_⟩ := ZF.exists_constantFunction Z J (source:=δ) zw
  obtain ⟨_,cof⟩ := cf.2.1
  obtainₛ U,_rel,lookup := ⟪i,j ∈ δ | i ∈ j⟫ using J
  have above i (hi : M.mem i δ) : ∃ j, M.mem j δ ∧ Rd_entry_d i j U := by
    obtain ⟨j,jd,ij⟩ := cof.1.2.2 i hi
    exact ⟨j,jd,(lookup _ _).mpr ⟨hi,jd,ij⟩⟩
  obtain ⟨p,fn,pick⟩ := gh_play_choice Z od ⟨w,wd⟩ δ above
  have produce i (hi : M.mem i δ) :
      ∃ d, (∃ γ, Rd_entry_d i γ p ∧ GhSTShorten Z T G N F h γ d) ∧
        (∃ κ, M.mem κ δ ∧ M.mem i κ ∧ GhSTSmallRow Z δ S κ d) ∧
        ∀ b, GhSTSpot Z d b i ↔ GhBooleanRowFirst Z T G N F h b i := by
    obtain ⟨γ,gd,ig⟩ := fn.2.1 i hi
    have lt := ((lookup i γ).mp (pick i hi γ ig)).2.2
    have init j (jg : M.mem j γ) := each j (od.transitive _ gd _ jg)
    obtain ⟨κ,Y,kd,gk,nu,inside⟩ := gh_st_regular_collect Z cf gd single init
    obtain ⟨d,short,small,eq⟩ := gh_st_shorten_exists Z N hw cf.1 wd row.graph.nodes wf labels
      (od.mem gd) ⟨i,lt⟩ gk kd nu single
      (fun j jg => by obtain ⟨a,ja,_⟩ := init j jg; exact ⟨a,ja⟩) inside
    exact ⟨d,⟨γ,ig,short⟩,⟨γ,gd,lt,small⟩,fun b => eq b i lt⟩
  obtainₛ _D,_ran,V,vf,law := ⟪i ∈ δ ↦ d |
    ∃ γ, rd_entry0_sat_l(i,γ,p) ∧ GhSTShorten(T,G,N,F,h,γ,d)⟫ using J
  case unique =>
    rintro i _ d e ⟨γ,ig,ud⟩ ⟨κ,ik,ue⟩
    obtain rfl := (fn0_function_l K fn).1.2 i γ κ ig ik
    exact gh_st_shorten_unique Z od row.graph.nodes ud ue
  have same i d (id' : Rd_entry_d i d V) b :
      GhSTSpot Z d b i ↔ GhBooleanRowFirst Z T G N F h b i := by
    obtain ⟨e,pv,_,eq⟩ := produce i (vf.input_mem_of_pairMember id')
    obtain rfl := vf.1.2 i d e id' ((law _ _).mpr ⟨vf.input_mem_of_pairMember id',pv⟩)
    exact eq b
  refine ⟨c,P,V,wd,tag,tags,pf,vf.1,?_,?_⟩
  · intro i hi
    obtain ⟨d,pv,width,eq⟩ := produce i hi
    obtain ⟨b,br,bi⟩ := fresh i hi
    exact ⟨d,(law i d).mpr ⟨hi,pv⟩,width,b,br,(eq b).mpr bi⟩
  intro _ i j d e b ia ja id' je _ bi bj
  obtain ⟨hi,ni⟩ := (same i d id' b).mp bi
  obtain ⟨hj,nj⟩ := (same j e je b).mp bj
  rcases od.compare_eq_l Z.1 (pf.input_mem_of_pairMember ia) (pf.input_mem_of_pairMember ja) with eq|ij|ji
  · exact eq
  · exact (nj i ij hi).elim
  exact (ni j ji hj).elim

theorem gh_st_bounded_table (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w δ)
    (wd : M.mem w δ) (first : GhSTFirstHits Z R δ S) :
    ∃ μ c P V, GhSTCellTable Z R δ S μ c P V := by
  obtain ⟨A,rows⟩ := gh_st_lower_rows Z hw inf.1 wd first
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  obtain ⟨μ,cf⟩ := ZF.cofinality_exists_l J Z lim
  rcases cf.2.2 δ (lim.hasCofinalOrdinalSequence_self Z J) with rfl|md
  · exact ⟨w,gh_st_regular_table Z hw cf wd rows first⟩
  exact ⟨μ,gh_st_cofinal_table Z inf.1.1 rows md cf.2.1⟩

def GhSTBoundedCells (w R δ S W : M.Domain) : Prop :=
  GhSTCells (M:=M) R δ W ∧
    ∃ μ c P V, GhSTCellTable Z R δ S μ c P V ∧
      ∀ i x, Rd_entry_d i x W ↔ M.mem i δ ∧ M.mem x R ∧ GhSTTaggedSpot Z w R c P V x i

theorem gh_st_trace_bounded_cells : GhTraced fun {N} W R => ∀ w θ δ S,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R → Theta (kp_pair_l (ZF.modelsKP W)) R θ →
    N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) w δ → N.mem w δ → N.mem δ θ →
    Fseq_space_d (kp_pair_l (ZF.modelsKP W)) w w S →
    ∃ Y E, GhSTBoundedCells W w R δ S Y ∧ GhSTCellOrder W w R δ Y E := by
  intro V C cnt pc tr v R A S outer sub ub seed D w θ δ Words real th inf wd dt fs
  let W := la_model_zf_l S D seed.transitive
  have first := gh_st_trace_first_hits V C cnt pc tr outer sub ub seed
    w θ δ Words real th inf wd dt fs
  obtain ⟨μ,c,P,U,table⟩ := gh_st_bounded_table W real.1 inf wd first
  obtain ⟨Y,cells,law⟩ := gh_st_tagged_cells W real inf.1.1 table
  obtain ⟨E,order⟩ := gh_st_cell_order W real δ Y
  exact ⟨Y,E,⟨cells,μ,c,P,U,table,law⟩,order⟩

#print axioms gh_st_regular_table
#print axioms gh_st_bounded_table
#print axioms gh_st_trace_bounded_cells
end UltimateL.Intro.RankMarker
