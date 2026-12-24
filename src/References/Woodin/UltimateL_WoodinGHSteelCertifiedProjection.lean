import UltimateL_WoodinGHNormCertificateDiagram
import UltimateL_WoodinGHOrdinalTreeTrace

/-! Positive and negative chart tests for an actual ordinary Suslin
tree. Absence of a named branch alone is not a negative test. The
negative packet contains the actual full section and an ordinal rank. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def steelBranch_m : Formula 1 5 :=
  mh_branch_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
private theorem steelBranch_closed : steelBranch_m.FreeClosed :=
  mh_branch_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
private theorem steelBranch_delta : steelBranch_m.IsDelta0 :=
  mh_branch_delta_l ..

private noncomputable def steelRank_m : Formula 1 7 :=
  .conj (mh_section_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
    (cg_rank0_m (.bound 0) (.bound 1) (.bound 4) (.bound 5) (.bound 6))
private theorem steelRank_closed : steelRank_m.FreeClosed :=
  ⟨mh_section_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
    cg_rank0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩
private theorem steelRank_delta : steelRank_m.IsDelta0 :=
  .conj (mh_section_delta_l ..) (cg_rank0_delta_l ..)

include Z in
private theorem steel_branch_read {w Q T y b : M.Domain} :
    Formula.satisfies (⟨fun i => [w,Q,T,y,b].get i,fun _ => w⟩ : Env M 5)
      steelBranch_m ↔ Mh_branch_d w Q T y b := by
  simp only [steelBranch_m,mh_branch_sat_l Z.1]
  rfl

include Z in
private theorem steel_rank_read {w Q T y S α h : M.Domain} :
    Formula.satisfies (⟨fun i => [w,Q,T,y,S,α,h].get i,fun _ => w⟩ : Env M 7)
      steelRank_m ↔ Mh_section_d w Q T y S ∧ Cg_rank_d w Q S α h := by
  simp only [steelRank_m,Formula.satisfies_conj_iff,mh_section_sat_l Z.1,cg_rank0_sat_l K]
  rfl

/-- The 6 real slots name y, ω, the alphabet product, tree, f and g.
The existential real names an actual branch. -/
noncomputable def ghSteelBranch_t : Rt_form_m 6 :=
  .existsR (gh_real_raw_t steelBranch_m steelBranch_closed 5 6
    (fun i => [2,3,4,1,0].get i))

/-- The three existential names denote the actual section, ordinal
rank bound and ranking function, not an attempted negative path. -/
noncomputable def ghSteelRank_t : Rt_form_m 6 :=
  .existsR (.existsR (.existsR
    (gh_real_raw_t steelRank_m steelRank_closed 7 8
      (fun i => [4,5,6,3,2,1,0].get i))))

section Named
variable {w R f g C H G y Q T ny nw nQ nT : M.Domain}
    (dg : GhNormCertificateDiagram Z w R f g C H G)
    (fn : M.IsSetFunctionFromTo J G R C)
    (vR : ∀ i : Fin 6, M.mem ([ny,nw,nQ,nT,f,g].get i) R)
    (vals : ∀ i : Fin 4, Rd_entry_d ([ny,nw,nQ,nT].get i) ([y,w,Q,T].get i) G)

include Z dg fn vR vals in
set_option maxHeartbeats 2500000 in
theorem gh_steel_named_branch_exact :
    Rt_truth_d H R ghSteelBranch_t (fun i => [ny,nw,nQ,nT,f,g].get i) ↔
      ∃ b, M.mem b C ∧ Mh_branch_d w Q T y b := by
  let v : Fin 6 → M.Domain := fun i => [ny,nw,nQ,nT,f,g].get i
  let slots : Fin 5 → Fin 7 := fun i => [2,3,4,1,0].get i
  have read (nb b : M.Domain) (nr : M.mem nb R) (named : Rd_entry_d nb b G) :
      Rt_truth_d H R (gh_real_raw_t steelBranch_m steelBranch_closed 5 6 slots) (Fin.cases nb v) ↔
        Mh_branch_d w Q T y b := by
    let s : Fin 7 → M.Domain := Fin.cases nb v
    let ρ : Env M 5 := ⟨fun i => [w,Q,T,y,b].get i,fun _ => w⟩
    have sr : ∀ i, M.mem (s (slots i)) R :=
      Fin.cases (vR 1) (Fin.cases (vR 2) (Fin.cases (vR 3) (Fin.cases (vR 0) (Fin.cases nr (fun i => i.elim0)))))
    have vs : ∀ i, Rd_entry_d (s (slots i)) (ρ.bound i) G :=
      Fin.cases (vals 1) (Fin.cases (vals 2) (Fin.cases (vals 3) (Fin.cases (vals 0)
        (Fin.cases named (fun i => i.elim0)))))
    exact (dg.evaluates steelBranch_m steelBranch_closed steelBranch_delta 5 6 slots s ρ
      rfl rfl sr vs).trans (steel_branch_read Z)
  constructor
  · rintro ⟨nb,nr,hit⟩
    obtain ⟨b,bc,named⟩ := fn.2.2 nb nr
    exact ⟨b,bc,(read nb b nr named).mp hit⟩
  · rintro ⟨b,bc,hit⟩
    obtain ⟨nb,nr,named⟩ := dg.surj b bc
    exact ⟨nb,nr,(read nb b nr named).mpr hit⟩

include Z dg fn vR vals in
set_option maxHeartbeats 3500000 in
theorem gh_steel_named_rank_exact :
    Rt_truth_d H R ghSteelRank_t (fun i => [ny,nw,nQ,nT,f,g].get i) ↔
      ∃ S α h, M.mem S C ∧ M.mem α C ∧ M.mem h C ∧
        Mh_section_d w Q T y S ∧ Cg_rank_d w Q S α h := by
  let v : Fin 6 → M.Domain := fun i => [ny,nw,nQ,nT,f,g].get i
  let slots : Fin 7 → Fin 9 := fun i => [4,5,6,3,2,1,0].get i
  have read (ns na nh S α h : M.Domain) (sr : M.mem ns R) (ar : M.mem na R) (hr : M.mem nh R)
      (sS : Rd_entry_d ns S G) (aα : Rd_entry_d na α G) (hh : Rd_entry_d nh h G) :
      Rt_truth_d H R (gh_real_raw_t steelRank_m steelRank_closed 7 8 slots)
        (Fin.cases nh (Fin.cases na (Fin.cases ns v))) ↔ Mh_section_d w Q T y S ∧ Cg_rank_d w Q S α h := by
    let s : Fin 9 → M.Domain := Fin.cases nh (Fin.cases na (Fin.cases ns v))
    let ρ : Env M 7 := ⟨fun i => [w,Q,T,y,S,α,h].get i,fun _ => w⟩
    have rs : ∀ i, M.mem (s (slots i)) R :=
      Fin.cases (vR 1) (Fin.cases (vR 2) (Fin.cases (vR 3) (Fin.cases (vR 0) (Fin.cases sr
        (Fin.cases ar (Fin.cases hr (fun i => i.elim0)))))))
    have vs : ∀ i, Rd_entry_d (s (slots i)) (ρ.bound i) G :=
      Fin.cases (vals 1) (Fin.cases (vals 2) (Fin.cases (vals 3) (Fin.cases (vals 0) (Fin.cases sS
        (Fin.cases aα (Fin.cases hh (fun i => i.elim0)))))))
    exact (dg.evaluates steelRank_m steelRank_closed steelRank_delta 7 8 slots s ρ
      rfl rfl rs vs).trans (steel_rank_read Z)
  constructor
  · rintro ⟨ns,sr,na,ar,nh,hr,hit⟩
    obtain ⟨S,sc,sS⟩ := fn.2.2 ns sr
    obtain ⟨α,ac,aα⟩ := fn.2.2 na ar
    obtain ⟨h,hc,hh⟩ := fn.2.2 nh hr
    exact ⟨S,α,h,sc,ac,hc,(read ns na nh S α h sr ar hr sS aα hh).mp hit⟩
  · rintro ⟨S,α,h,sc,ac,hc,hit⟩
    obtain ⟨ns,sr,sS⟩ := dg.surj S sc
    obtain ⟨na,ar,aα⟩ := dg.surj α ac
    obtain ⟨nh,hr,hh⟩ := dg.surj h hc
    exact ⟨ns,sr,na,ar,nh,hr,(read ns na nh S α h sr ar hr sS aα hh).mpr hit⟩

end Named

include Z in
/-- Actual section rank gives global nonmembership, even if the naming
chart is not a model of ZF or is missing other infinite branches. -/
theorem gh_steel_rank_excludes_projection {w Q F T y S α h : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q F) (tree : Tree_d F T)
    (sec : Mh_section_d w Q T y S) (rank : Cg_rank_d w Q S α h) :
    ¬ Tp_projection_d J w w Q F T y := by
  rintro ⟨b,hb⟩
  have branch := (mh_branch_iff_l Z hw space).mpr hb
  have bt := (Mh_section_d.branch_l Z hw space sec hb.1 branch.2.1).mpr branch
  exact Cg_rank_d.no_branch_l Z hw space (Mh_section_d.tree_l Z space tree sec) rank hb.1 bt

include Z in
/-- Genuine projection dichotomy for a wellordered ordinary tree. The
negative witness is a surjective ordinal rank of the actual section. -/
theorem gh_steel_projection_certificate {w R Q F T y κ h : M.Domain}
    (real : Baire_d J w R) (yr : M.mem y R)
    (ord : M.IsOrdinal κ) (inj : M.IsSetInjectionFromTo J h F κ)
    (space : Fseq_space_d J w Q F) (tree : Tree_d F T) :
    (∃ b, Mh_branch_d w Q T y b) ∨
      ∃ S α r, Mh_section_d w Q T y S ∧ Cg_rank_d w Q S α r ∧ M.IsSetSurjectiveOnto J r S α := by
  by_cases hit : Tp_projection_d J w w Q F T y
  · obtain ⟨b,hb⟩ := hit
    exact .inl ⟨b,(mh_branch_iff_l Z real.1 space).mpr hb⟩
  · obtain ⟨S,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T y
    have fy := fn0_of_function_l K ((real.2 y).mp yr)
    have ts := Mh_section_d.tree_l Z space tree sec
    obtain ⟨α,r,rank,onto⟩ := gh_wellordered_tree_rank Z real.1 ord inj space ts (fun b bf bt =>
      hit ⟨b,(mh_branch_iff_l Z real.1 space).mp ((Mh_section_d.branch_l Z real.1 space sec bf fy).mp bt)⟩)
    exact .inr ⟨S,α,r,sec,rank,onto⟩

include Z in
/-- A checked one-of-two certificate in the real-named chart gives
both actual projection signs. The rank certificate, not absence of
a branch in the chart, justifies the converse. -/
theorem gh_steel_chart_projection_signs {w R f g C H G y Q T F ny nw nQ nT : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q F) (tree : Tree_d F T)
    (dg : GhNormCertificateDiagram Z w R f g C H G)
    (fn : M.IsSetFunctionFromTo J G R C)
    (vR : ∀ i : Fin 6, M.mem ([ny,nw,nQ,nT,f,g].get i) R)
    (vals : ∀ i : Fin 4, Rd_entry_d ([ny,nw,nQ,nT].get i) ([y,w,Q,T].get i) G)
    (complete : Rt_truth_d H R ghSteelBranch_t (fun i => [ny,nw,nQ,nT,f,g].get i) ∨
      Rt_truth_d H R ghSteelRank_t (fun i => [ny,nw,nQ,nT,f,g].get i)) :
    (Rt_truth_d H R ghSteelBranch_t (fun i => [ny,nw,nQ,nT,f,g].get i) ↔
      Tp_projection_d J w w Q F T y) ∧
    (Rt_truth_d H R ghSteelRank_t (fun i => [ny,nw,nQ,nT,f,g].get i) ↔
      ¬ Tp_projection_d J w w Q F T y) := by
  have pos := gh_steel_named_branch_exact Z dg fn vR vals
  have neg := gh_steel_named_rank_exact Z dg fn vR vals
  have p : Rt_truth_d H R ghSteelBranch_t (fun i => [ny,nw,nQ,nT,f,g].get i) →
      Tp_projection_d J w w Q F T y := by
    intro h
    obtain ⟨b,_,branch⟩ := pos.mp h
    exact ⟨b,(mh_branch_iff_l Z hw space).mp branch⟩
  have n : Rt_truth_d H R ghSteelRank_t (fun i => [ny,nw,nQ,nT,f,g].get i) →
      ¬ Tp_projection_d J w w Q F T y := by
    intro h
    obtain ⟨S,α,r,_,_,_,sec,rank⟩ := neg.mp h
    exact gh_steel_rank_excludes_projection Z hw space tree sec rank
  exact ⟨⟨p,fun hit => complete.elim id (fun h => (n h hit).elim)⟩,
    ⟨n,fun no => complete.elim (fun h => (no (p h)).elim) id⟩⟩

#print axioms gh_steel_named_branch_exact
#print axioms gh_steel_named_rank_exact
#print axioms gh_steel_projection_certificate
#print axioms gh_steel_chart_projection_signs
end UltimateL.Intro.RankMarker
