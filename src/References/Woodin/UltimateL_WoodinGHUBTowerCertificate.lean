import UltimateL_WoodinGHUBTowerAgreement
import UltimateL_WoodinGHUBTopologyCut

/-! A Baire certificate for every actual comparison row of a tree
fixed by the countable stationary tower. Only the named tree must be
fixed. We never transfer a dense-meeting assertion by replacing a
pointwise image by the image of the entire dense family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBAllWrong / ghUBAllWrong_m (R A X Q f L B) in M :=
  ⟪∀ s ∈ B, GhUBWrong(R,A,X,Q,f,L,s)⟫

variable {w R V δ κ T : M.Domain}

def GhUBFixedTree (w V κ T : M.Domain) : Prop :=
  ∀ {P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G),
    Ct_carrier_d I w V P → ∀ a : CountablePresentation C order gen,
      a.i.map (a.j κ)=a.e.map κ ∧ a.i.map (a.j T)=a.e.map T

set_option maxHeartbeats 3800000 in
theorem gh_ub_tower_certificate (count : ∃ g : Nat → M.Domain, Function.Surjective g)
    (real : Baire_d I w R) (wd : Woodin_d I δ) (rank : V_d I δ V)
    {Y F n A : M.Domain} (sh : GhUBTreeShape Z w κ Y F T) (nw : M.mem n w)
    (row : GhUBLeftScaleRow Z w R Y F T n A) (fixedTree : GhUBFixedTree C w V κ T)
    {X τ f : M.Domain} (tv : M.mem τ V) (top : Topology (M:=M) X τ)
    (cont : Continuous (M:=M) w R X τ f) :
    ∃ H, BaireCertificate (M:=M) w R A X τ f H := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,O,pos⟩ := open_poset Z top
  have ne : ∃ x, M.mem x X := Classical.byContradiction fun no => bad (empty_baire Z w R A f top no)
  obtain ⟨L,op,decide⟩ := gh_ub_decision_open Z pos ne cont real Y F T n
  have lim : M.IsLimitOrdinal δ := by
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd
    exact reg.isLimitOrdinal
  obtain ⟨S,B,sv,ts,qs,all,cond,un,fail⟩ := gh_ub_wrong_condition C real.1 pos bad op rank lim tv
  obtain ⟨P,U,car,order,ord,_⟩ := ct_rank_exists_l C real.1 lim rank
  obtain ⟨enum,onto⟩ := count
  have bp := (car B).mpr cond
  obtain ⟨G,gen,bg⟩ := internal_generic_l ord enum onto bp (fun eq => KP.mem_irrefl_d K P (eq ▸ bp))
  let a := actualTower C order gen real.1 wd rank car
  let N := ft_structure_l Z order gen
  let ZN := ZFC.models_zf_l (ft_models_zfc_l C real.1 rank (Ct_carrier_d.refines_l I car) order gen)
  have el : Elementary a.j := countable_elementary C order gen real.1 rank car a
  have pts r (rg : G r) : ∃ t, M.mem t r := by
    obtain ⟨_,_,_,_,stat⟩ := ((car r).mp (gen.proper r rg).1).1
    exact stat.2.2.1
  have mem b c : N.mem (a.j b) (a.j c) ↔ M.mem b c :=
    ft_image_member_l Z order gen pts (a.image b) (a.image c)
  obtain ⟨s,F₀,sb,images,fixed,chart⟩ := gh_ub_meeting_seed C order gen real.1 wd rank car a sv ts un bg
  let ρ : Env M 7 := ⟨fun l => [R,A,X,Q,f,L,B].get l,fun _ => w⟩
  have wrong : GhUBAllWrong (M:=N) (a.j R) (a.j A) (a.j X) (a.j Q) (a.j f) (a.j L) (a.j B) :=
    (ghUBAllWrong_sat_l ZN.1 (image_env_l a.j ρ) (.bound 0) (.bound 1) (.bound 2)
      (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp
      ((el _ (ghUBAllWrong_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).mp
        ((ghUBAllWrong_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)
          (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr fail))
  obtain ⟨x,point,hit,miss⟩ := wrong s sb
  let H := fun p => M.mem p Q ∧ N.mem x (a.j p)
  have g : Generic_d M Q O Q H := gh_ub_old_generic Z el pos point images all hit mem
  obtain ⟨v,vg⟩ := gh_ub_meeting_realize C order gen real.1 rank car a qs images fixed chart (pos.cond Z) g
  obtain ⟨k,h,b,ground,gh,sel,read⟩ := decide H g
  have comm r := vg _ _ (ground r)
  have ce := preserves_zfc_l (pos.cond Z) C g
  have lift := Measure.lift_fn Z ZN a.j el cont.1
  obtain ⟨y,yr,xy⟩ := lift.2.1 x point
  have same := gh_ub_selected_point C order gen real.1 wd rank car a pos cont real point yr xy
    g (ZFC.models_zf_l ce) k v comm gh sel
  obtain ⟨height,tree⟩ := fixedTree order gen car a
  have agree := gh_ub_tower_agree C order gen real.1 wd rank car a real sh nw row height tree yr ce k v comm sel.1 same
  have correct := read.trans agree
  apply miss
  constructor
  · intro xl
    obtain ⟨z,zl,_⟩ := gh_ub_el_overlap el xl xl
    exact ⟨y,yr,xy,correct.mp ⟨(pos.carrier L).mpr ⟨op,z,zl⟩,xl⟩⟩
  rintro ⟨z,zr,xz,za⟩
  obtain rfl := lift.2.2 _ point _ yr _ zr xy xz
  exact (correct.mpr za).2

theorem gh_ub_fixed_tree_rows (count : ∃ g : Nat → M.Domain, Function.Surjective g)
    (real : Baire_d I w R) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (cut : GhTopologicalCut (M:=M) w R V)
    {Y F n A : M.Domain} (sh : GhUBTreeShape Z w κ Y F T) (nw : M.mem n w)
    (row : GhUBLeftScaleRow Z w R Y F T n A) (fixedTree : GhUBFixedTree C w V κ T) :
    UniversalBaire (M:=M) w R A :=
  cut A (fun d da => ((row d).mp da).1) fun _ _ _ tv top cont =>
    gh_ub_tower_certificate C count real wd rank sh nw row fixedTree tv top cont

#print axioms gh_ub_tower_certificate
#print axioms gh_ub_fixed_tree_rows
end UltimateL.Intro.RankMarker
