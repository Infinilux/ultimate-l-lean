import UltimateL_WoodinGHGraphWF
import UltimateL_WoodinGHStrict

/-! A test for a fixed formula on the real names before collapse.
All charts may be reselected. In particular, neither the ground seed
nor its name occurs in the selection test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhRealRow (ω R P a x : M.Domain) : Prop :=
  ∃ T h C i, M.TransitiveSet T ∧ Kh_counted_d ω h ∧ GhCountedChart Z ω R P T h C ∧
    Rd_entry_d i x h ∧ Rd_entry_d i a C

def GhGraphTest (ω R f g x E P : M.Domain) (φ : Formula 1 2) : Prop :=
  M.MemberSubset E R ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) ∧
    GhNoRealChain (M := M) ω f g R P ∧
    (∀ a b, M.mem a R → M.mem b R → GhPredEq R P a b →
      ∀ u, M.mem u R → Rd_entry_d a u P → Rd_entry_d b u P) ∧
    (∀ y, M.mem y R → ∃ a, M.mem a R ∧ GhRealRow Z ω R P a y) ∧
    ∃ h : ∃ a, M.mem a R,
      let N := smdl_structure_l J (R := P) h
      ∃ a : N.Domain, GhRealRow Z ω R P a.val x ∧
        Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env N 1) (ghSomeSeed_m .newest) ∧
        Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env N 1) (gh_raw_od_m φ)

theorem gh_real_row_of_cover {ω R P Y F x : M.Domain} (real : Baire_d J ω R)
    (choice : Rcc_d J ω R) (all : M.MemberSubset R Y)
    (wf : Wc_map_d R P Y F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (xr : M.mem x R) : ∃ a, M.mem a R ∧ GhRealRow Z ω R P a x ∧ Rd_entry_d a x F := by
  obtain ⟨T,h,tc,fn,onto,small⟩ := gh_real_tc_enumeration Z real xr
  obtain ⟨i,iw,ix⟩ := onto x tc.2.1
  obtain ⟨C,chart,read⟩ := gh_counted_chart_in_source Z choice tc.1
    (tc.2.2 Y wf.transitive (all _ xr)) fn onto wf edge
  obtain ⟨a,ar,ia⟩ := chart.names.2.2 i iw
  exact ⟨a,ar,⟨T,h,C,i,tc.1,small,chart,ix,ia⟩,read i x a ix ia⟩

theorem gh_real_row_value {ω R P Y F a x : M.Domain} (wf : Wc_map_d R P Y F)
    (congr : ∀ a b, M.mem a R → M.mem b R → GhPredEq R P a b →
      ∀ u, M.mem u R → Rd_entry_d a u P → Rd_entry_d b u P)
    (row : GhRealRow Z ω R P a x) : Rd_entry_d a x F := by
  obtain ⟨T,h,C,i,tr,_,chart,ix,ia⟩ := row
  obtain ⟨y,_,ay⟩ := wf.function.2.1 a (chart.names.output_mem_of_pairMember ia)
  exact gh_counted_chart_fixed Z tr chart wf congr ix ia ay ▸ ay

theorem gh_graph_test_of_code {ω R f g x E P : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g)
    (choice : Rcc_d J ω R) (xr : M.mem x R)
    (code : GhSelectedCode (M := M) ω R f g x E P) :
    ∃ φ : Formula 1 2, φ.FreeClosed ∧ GhGraphTest Z ω R f g x E P φ := by
  obtain ⟨sub,read,Y,F,A,S,wf,edge,sa,seed,law,sy,ready⟩ := code
  have all : M.MemberSubset R Y := by
    obtain ⟨a,pa,tc⟩ := seed
    exact wf.transitive R (wf.transitive S sy R (tc.1 a tc.2.1 R ((pa R).mpr (.inr rfl))))
  obtain ⟨a,ar,row,ax⟩ := gh_real_row_of_cover Z real choice all wf edge xr
  let p := ghCountedQuery Z real idx read
  let t : p.raw.Domain := ⟨a,ar⟩
  have cg := gh_forward_congr Z wf edge
  have defn := (gh_collapse_defined_iff Z p wf cg t ax).mpr law
  obtain ⟨φ,cl,test⟩ := (rawDefinedAt_iff_some_hc_sentence Z p.hne t).mp defn
  have seedTest := (gh_collapse_seed_iff Z p wf cg t all).mpr ⟨A,S,sa,seed,sy,ready⟩
  refine ⟨φ,cl,sub,read,gh_no_real_chain Z real idx (wf.well_founded_l (ZF.modelsKP Z)),
    cg,?_,p.hne,t,row,seedTest,test⟩
  intro y yr
  obtain ⟨b,br,by',_⟩ := gh_real_row_of_cover Z real choice all wf edge yr
  exact ⟨b,br,by'⟩

theorem gh_code_of_graph_test {V : Structure.{0}} (C : V.Models ZFC)
    (e : FullMap M V) {ω R f g x E P : M.Domain} (real : Baire_d J ω R)
    (full : Baire_d (pairs C) (e.map ω) (e.map R)) (idx : Kc_index_d J ω f g)
    {φ : Formula 1 2} (cl : φ.FreeClosed) (test : GhGraphTest Z ω R f g x E P φ) :
    GhSelectedCode (M := M) ω R f g x E P := by
  obtain ⟨sub,read,no,cg,rows,_,a,row,seedTest,odTest⟩ := test
  obtain ⟨Y,F,wf⟩ := wc_map_exists_l Z (gh_wf_of_no_real_chain Z C e real full idx no)
  have all : M.MemberSubset R Y := by
    intro y yr
    obtain ⟨b,_,hit⟩ := rows y yr
    exact (wf.function.bound_l (gh_real_row_value Z wf cg hit)).2
  let p := ghCountedQuery Z real idx read
  obtain ⟨A,S,sa,seed,sy,ready⟩ := (gh_collapse_seed_iff Z p wf cg a all).mp seedTest
  have ax := gh_real_row_value Z wf cg row
  have law := (gh_collapse_defined_iff Z p wf cg a ax).mp
    ((rawDefinedAt_iff_some_hc_sentence Z p.hne a).mpr ⟨φ,cl,odTest⟩)
  exact ⟨sub,read,Y,F,A,S,wf,fun _ _ _ _ => wf.member_l Z cg,sa,seed,law,sy,ready⟩

#print axioms gh_graph_test_of_code
#print axioms gh_code_of_graph_test
end UltimateL.Intro.RankMarker
