import UltimateL_WoodinGHSlidingCover
import UltimateL_WoodinGHLocalChartExtend
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

include Z in
set_option maxHeartbeats 920000 in
/-- An actual internally countable cofinality at a ready carrier suffices
to build a cofinal directed cover for any fixed finite queries. The cover
has the requested finite parameters, all members of the seed and the seed
itself, with every local naming graph in the original carrier. -/
theorem gh_sliding_actual
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (cf : M.IsCofinality J w β) (Φ : Lr_family)
    (l : List M.Domain) (params : ∀ y ∈ l, M.mem y U) :
    ∃ H Q, M.MemberSubset H U ∧ M.mem S H ∧ M.MemberSubset S H ∧
      (∀ y ∈ l, M.mem y H) ∧ GhSlideNames Z w R U H Q ∧ GhSlidingQueryCover S β U H Φ := by
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ru := tu S su R rs
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z up tu su ready
  obtain ⟨b,bb,C,jc,all⟩ := gh_support_finite Z lim up (S::l) (List.forall_mem_cons.mpr ⟨su,params⟩)
  have tc := ja_transitive_l S P₀ seed.transitive jc.2
  have cu := ja_mem_l S P₀ bb jc.2 up.2
  obtain ⟨sc,lc⟩ := List.forall_mem_cons.mp all
  obtain ⟨F,fu,ff,seedhit,r,_,rs'⟩ := gh_local_seed_base Z real idx lim up cu sc (tc S sc) ar seed
  obtain ⟨I,iu,fn,save,lparam⟩ := gh_local_chart_extend Z real idx lim seed.transitive up ru cu
    fu ff l lc
  have fnU : M.IsSetFunctionFromTo J I R U := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro t tr
    obtain ⟨y,yc,ty⟩ := fn.2.2 t tr
    exact ⟨y,tu C cu y yc,ty⟩
  obtain ⟨p,pr,ps⟩ := save r S rs'
  obtain ⟨D,cat⟩ := gh_slide_catalog Z tu ⟨⟨S,su⟩⟩ Φ
  obtain ⟨L,co⟩ := cf.2.1
  obtain ⟨e,e0,ew⟩ := real.1.1.1
  obtain ⟨Q,qf,act,steps,start⟩ := gh_sliding_chain Z real idx dc seed ar up su ready cat co e0 ew iu
    fnU ⟨p,ps⟩
  obtain ⟨H,sub,names,cover⟩ := gh_sliding_cover Z real.1 seed.transitive tu cat co qf act steps
  obtain ⟨G,_,eg⟩ := qf.2.2 e ew
  have enter y (h : ∃ t, M.mem t R ∧ Rd_entry_d t y I) : M.mem y H := by
    obtain ⟨t,tr,ty⟩ := h
    obtain ⟨v,vr,vy⟩ := start G eg t tr y ty
    exact (names.2.2 y).mpr ⟨e,ew,G,eg,v,vr,vy⟩
  refine ⟨H,Q,sub,enter S ⟨p,pr,ps⟩,?_,fun y h => enter y (lparam y h),names,cover⟩
  intro y ys
  obtain ⟨r,_,ry⟩ := seedhit y ys
  exact enter y (save r y ry)

include Z in
theorem gh_sliding_first_root
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (first : GhFirstRootAt (M:=M) S x β) (Φ : Lr_family)
    (l : List M.Domain) (params : ∀ y ∈ l, M.mem y U) :
    ∃ H Q, M.MemberSubset H U ∧ M.mem S H ∧ M.MemberSubset S H ∧
      (∀ y ∈ l, M.mem y H) ∧ GhSlideNames Z w R U H Q ∧ GhSlidingQueryCover S β U H Φ :=
  gh_sliding_actual Z real idx dc seed ar up su ready
    (gh_first_root_cof_omega Z real dc seed first) Φ l params

#print axioms gh_sliding_actual
#print axioms gh_sliding_first_root
end UltimateL.Intro.RankMarker
