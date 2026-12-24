import UltimateL_WoodinGHInfinitaryPure
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! The survival test at Hartogs of a word bound detects exactly the
nonempty sections of an ordinal tree. All levels are internal ordinals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- A level address in the product of the tag, word and ordinal spaces. -/
set_predicate GhLev / ghLev_m (a t s i) in M :=
  ⟪∃ p, kpair0_sat_l(p,s,i) ∧ kpair0_sat_l(a,t,p)⟫

set_predicate GhSurvives / ghSurvives_m (z V s i) in M :=
  ⟪∃ a ∈ V, GhLev(a,z,s,i)⟫

variable {w Q F T ρ h Λ d z V : M.Domain}

def GhSurvivalLaw (w Q F T d z V : M.Domain) : Prop :=
  ∀ s, M.mem s F → ∀ i, M.mem i d → (GhSurvives (M:=M) z V s i ↔
    M.mem s T ∧ ∀ j, M.mem j i → ∃ t, M.mem t F ∧ Tb_step_d w Q s t ∧ GhSurvives (M:=M) z V t j)

include Z in
private theorem succ_on_path (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F)
    {p s} (pf : M.IsSetFunctionFromTo I p w Q) (sf : M.mem s F) (sp : M.MemberSubset s p) :
    ∃ t, M.mem t F ∧ Tb_step_d w Q s t ∧ M.MemberSubset t p := by
  obtain ⟨n,nw,fn⟩ := (fs s).mp sf
  obtain ⟨m,suc,mw⟩ := hw.1.2 n nw
  obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z hw pf mw
  have st : M.MemberSubset s t := by
    intro v vs
    obtain ⟨a,b,pr⟩ := fn.1.1 v vs
    have an := fn.input_mem_of_pairMember (show Rd_entry_d a b s from ⟨v,pr,vs⟩)
    obtain ⟨u,pr',ut⟩ := (cut.2 a b).mpr ⟨(suc a).mpr (.inl an),v,pr,sp v vs⟩
    exact I.unique pr' pr ▸ ut
  exact ⟨t,(fs t).mpr ⟨m,mw,ft⟩,⟨n,nw,m,mw,fn0_of_function_l K fn,fn0_of_function_l K ft,suc,st⟩,
    (ds_restrict_iff_l I ft pf.1).mp cut⟩

/-- No branch implies a rank strictly below the cutoff. A purported
survivor above its rank gives another such survivor of smaller rank. -/
theorem gh_survival_iff_branch (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F)
    (tree : Tree_d (M:=M) F T) (ord : M.IsOrdinal ρ) (inj : M.IsSetInjectionFromTo I h F ρ)
    (hart : M.IsHartogsNumber I Λ ρ) (od : M.IsOrdinal d) (ld : M.mem Λ d)
    (zero : ∀ a, ¬ M.mem a z) (zw : M.mem z w) (law : GhSurvivalLaw (M:=M) w Q F T d z V) :
    GhSurvives (M:=M) z V z Λ ↔ ∃ p, M.IsSetFunctionFromTo I p w Q ∧ Branch_d F T p := by
  classical
  have zf := (fs z).mpr ⟨z,zw,ds_empty_fun_l I zero⟩
  constructor
  · intro live
    apply Classical.byContradiction
    intro no
    obtain ⟨α,r,rank,onto⟩ := gh_wellordered_tree_rank Z hw ord inj fs tree (fun p pf pb => no ⟨p,pf,pb⟩)
    obtain ⟨_,ci⟩ := ZF.exists_inclusionInjection Z I tree.1
    have size := ZF.ordinal_image_bound_l I Z ord (ZF.exists_compositionInjection Z I ci inj)
      (fn0_function_l K rank.function) onto
    have small := (hart.2 α rank.ordinal).mpr size
    obtainₛ A,ca := ⟪a ∈ α | ∃ s ∈ T, rd_entry0_sat_l(s,a,r) ∧ ∃ i ∈ d, a ∈ i ∧ GhSurvives(z,V,s,i)⟫
    have zt := ((law z zf Λ ld).mp live).1
    obtain ⟨b,ba,zb⟩ := rank.function.2.1 z zt
    obtain ⟨a,aa,min⟩ := KP.mem_minimal_exists_d K
      ⟨b,(ca b).mpr ⟨ba,z,zt,zb,Λ,ld,hart.1.transitive α small b ba,live⟩⟩
    obtain ⟨_,s,st,sa,i,id',ai,si⟩ := (ca a).mp aa
    obtain ⟨t,tf,step,ta⟩ := ((law s (tree.1 s st) i id').mp si).2 a ai
    have ad := od.transitive i id' a ai
    have tt := ((law t tf a ad).mp ta).1
    obtain ⟨c,cc,tc⟩ := rank.function.2.1 t tt
    have lt := rank.decrease s t a c sa tc step
    exact min c ((ca c).mpr ⟨cc,t,tt,tc,a,ad,lt,ta⟩) lt
  · rintro ⟨p,pf,pb⟩
    apply Classical.byContradiction
    intro bad
    obtainₛ A,ca := ⟪i ∈ d | ∃ s ∈ F, s ⊆ p ∧ ¬ GhSurvives(z,V,s,i)⟫
    obtain ⟨i,ia,min⟩ := KP.mem_minimal_exists_d K
      ⟨Λ,(ca Λ).mpr ⟨ld,z,zf,fun a az => (zero a az).elim,bad⟩⟩
    obtain ⟨id',s,sf,sp,fail⟩ := (ca i).mp ia
    refine fail ((law s sf i id').mpr ⟨pb s sf sp,?_⟩)
    intro j ji
    obtain ⟨t,tf,step,tp⟩ := succ_on_path Z hw fs pf sf sp
    exact ⟨t,tf,step,Classical.byContradiction fun miss =>
      min j ((ca j).mpr ⟨od.transitive i id' j ji,t,tf,tp,miss⟩) ji⟩

/-- An incompatible section is witnessed by an actual finite prefix. -/
set_predicate GhMismatch / ghMismatch_m (w Q T s t) in M :=
  ⟪s ∉ T ∨ ∃ n ∈ w, Fn0_d(n,Q,s) ∧ ¬ Mh_match_d(n,w,Q,t,s)⟫

theorem gh_mismatch_iff {S x A s : M.Domain} (hw : M.IsOmega w)
    (fs : Fseq_space_d I w Q F) (words : Fseq_space_d I w w S)
    (xf : M.IsSetFunctionFromTo I x w w) (sec : Mh_section_d w Q T x A) (sf : M.mem s F) :
    (∃ t, M.mem t S ∧ GhMismatch (M:=M) w Q T s t ∧ M.MemberSubset t x) ↔ ¬ M.mem s A := by
  obtain ⟨n,nw,fn⟩ := (fs s).mp sf
  constructor
  · rintro ⟨t,_,miss,tx⟩ sa
    have st := sec.1 s sa
    obtain ⟨m,_,fm,match'⟩ := (sec.2 s st).mp sa
    obtain ⟨l,_,fl,fail⟩ := miss.resolve_left (fun h => h st)
    obtain rfl := (fn0_function_l K fm).2.1.eq Z.1 (fn0_function_l K fl).2.1
    apply fail
    rintro i im a aw ⟨p,pr,pt⟩
    exact match' i im a aw ⟨p,pr,tx p pt⟩
  · intro no
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z hw xf nw
    refine ⟨t,(words t).mpr ⟨n,nw,ft⟩,?_,(ds_restrict_iff_l I ft xf.1).mp cut⟩
    by_cases st : M.mem s T
    · refine .inr ⟨n,nw,fn0_of_function_l K fn,?_⟩
      intro match'
      exact no ((sec.2 s st).mpr ⟨n,nw,fn0_of_function_l K fn,fun i hi a aw ia =>
        match' i hi a aw ((cut.2 i a).mpr ⟨hi,ia⟩)⟩)
    · exact .inl st

#print axioms gh_survival_iff_branch
#print axioms gh_mismatch_iff
end UltimateL.Intro.RankMarker
