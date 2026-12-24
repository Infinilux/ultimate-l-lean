import UltimateL_WoodinGHKWPrikryFusion
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! The actual exterior Prikry extension adds no new subsets of
any ground set the ground can inject into omega. This is a statement
about the full name quotient and the interpretation of old sets,
not just about individual ground conditions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate GhKWSettled / ghKWSettled_m (P O I H r) in M using Z.1 :=
  ⟪∀ i∈I, ∀ C, rd_entry0_sat_l(i,C,H) → r∈C ∨ ∀ q∈P, rd_entry0_sat_l(q,r,O) → q∉C⟫

theorem gh_kw_generic_trace {w D U S E P O I H B0 : M.Domain}
    (f : GhKWFrame Z w D U S E P O) (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w)
    (fam : Fn0_d I B0 H) (regular : ∀ i C, Rd_entry_d i C H → Regular_d M P O P (fun q => M.mem q C))
    {G : M.Domain → Prop} (gen : Generic_d M P O P G) :
    ∃ A, M.MemberSubset A I ∧ ∀ i, M.mem i I → ∀ C, Rd_entry_d i C H →
      (M.mem i A ↔ ∃ q, G q ∧ M.mem q C) := by
  obtainₛ B,read := ⟪r∈P | GhKWSettled(P,O,I,H,r)⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  have dense : Dense_d M P O P (fun q => M.mem q B) b := by
    intro p pb
    obtain ⟨s,ss,F,fe,pair⟩ := (f.cond p).mp pb.1
    obtain ⟨_,r,_,_,_,below,yes⟩ := gh_kw_simultaneous Z f cc small fam regular ss
      (fn0_of_function_l K ((f.upper F).mp fe)) pair
    exact ⟨r,below,(read r).mpr ⟨below.1,fun i _ C ic => (yes i C ic).imp id
      (fun h q qp qr => h q ⟨qp,fun eq => KP.mem_irrefl_d K P (eq ▸ qp),qr⟩)⟩⟩
  obtain ⟨r,rg,rb⟩ := gen.meets b bg B dense
  have yes := ((read r).mp rb).2
  obtainₛ A,ar := ⟪i∈I | ∃ C, rd_entry0_sat_l(i,C,H) ∧ r∈C⟫
  refine ⟨A,fun i ia => ((ar i).mp ia).1,fun i ii C ic => ?_⟩
  constructor
  · intro ia
    obtain ⟨_,C',ic',rc⟩ := (ar i).mp ia
    exact ⟨r,rg,(fn0_function_l K fam).1.2 i C' C ic' ic ▸ rc⟩
  · rintro ⟨q,qg,qc⟩
    apply (ar i).mpr
    refine ⟨ii,C,ic,(yes i ii C ic).resolve_right ?_⟩
    intro no
    obtain ⟨v,vg,vr,vq⟩ := gen.directed r q rg qg
    have vp := gen.proper v vg
    exact no v vp.1 vr ((regular i C ic).1 q v (gen.proper q qg).1 ⟨vp.1,vp.2,vq⟩ qc)

set_predicate GhKWTraceRow / ghKWTraceRow_m (P O b t i C) in M using Z.1 :=
  ⟪∀ q, q∈C ↔ q∈P ∧ ∃ s, check_sat_l(b,i,s) ∧ mem_force_sat_l(P,O,P,q,s,t)⟫

include Z in
theorem gh_kw_name_truth_rows {P O b t : M.Domain} (pre : Cond_order_d M P O P)
    (bp : M.mem b P) (I : M.Domain) :
    ∃ B0 H, Fn0_d I B0 H ∧ (∀ i C, Rd_entry_d i C H ↔ M.mem i I ∧ GhKWTraceRow P O b t i C) ∧
      ∀ i C, Rd_entry_d i C H → Regular_d M P O P (fun q => M.mem q C) := by
  obtainₛ B0,pow := ⟪𝒫(P)⟫
  obtainₛ (point) H,hf,hr := ⟪i∈I ↦ C∈B0 | GhKWTraceRow(P,O,b,t,i,C)⟫ using J
  case value =>
    intro i _
    obtainₛ C,read := ⟪q∈P | ∃ s, check_sat_l(b,i,s) ∧ mem_force_sat_l(P,O,P,q,s,t)⟫
    exact ⟨C,(pow C).mpr (fun q qc => ((read q).mp qc).1),read,fun C' read' =>
      Z.1.eq_of_same_members C C' fun q => (read q).trans (read' q).symm⟩
  refine ⟨B0,H,fn0_of_function_l K hf,hr,?_⟩
  intro i C ic
  obtain ⟨s,sc,_,_⟩ := zf_check_l M Z bp i
  have law q : M.mem q C ↔ M.mem q P ∧ Mem_force_d M P O P q s t :=
    (((hr i C).mp ic).2 q).trans (and_congr_right fun _ => ⟨fun ⟨s',cs,forced⟩ =>
      check_unique_l M Z.1 (check_ind_l M Z) b i s' s cs sc ▸ forced,fun h => ⟨s,sc,h⟩⟩)
  have reg := regular_mem_l pre s t
  exact ⟨fun p q pp qp pc => (law q).mpr ⟨qp.1,reg.1 p q pp qp ((law p).mp pc).2⟩,
    fun p pp pn dense => (law p).mpr ⟨pp,reg.2 p pp pn (fun q qp => by
      obtain ⟨r,rq,rc⟩ := dense q qp
      exact ⟨r,rq,((law r).mp rc).2⟩)⟩⟩

theorem gh_kw_extension_small_powersets {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) {G : M.Domain → Prop} (gen : Generic_d M P O P G) :
    let V := extension_l M Z P O P G
    ∃ e : FullMap M V, (∀ a, Gval_d M P O P G a (e.map a)) ∧
      ∀ I, M.CardinalLessOrEqual J I w → ∀ x : V.Domain,
        V.MemberSubset x (e.map I) → ∃ A, M.MemberSubset A I ∧ e.map A=x := by
  let V := extension_l M Z P O P G
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨j,cv,jf,ji⟩ := check_map_l f.preorder Z gen bg
  let e : FullMap M V := ⟨j,ji,jf⟩
  refine ⟨e,fun a => (gval_check_map_l f.preorder Z gen bg j cv a (j a)).mpr rfl,?_⟩
  intro I small x sub
  obtain ⟨t,_,tx⟩ := value_name_l x
  obtain ⟨_,H,hf,read,regular⟩ := gh_kw_name_truth_rows Z f.preorder (t:=t) (gen.proper b bg).1 I
  obtain ⟨A,ai,hit⟩ := gh_kw_generic_trace Z f cc small hf regular gen
  have law i (ii : M.mem i I) : M.mem i A ↔ V.mem (j i) x := by
    obtain ⟨C,_,ic⟩ := hf.2.1 i ii
    obtain ⟨s,cs,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 i
    refine (hit i ii C ic).trans ((exists_congr fun q => and_congr_right fun qg => ?_).trans
      (qval_mem_forcing_l f.preorder Z gen (cv i s cs) tx))
    exact (((read i C).mp ic).2 q).trans ⟨fun ⟨_,s',cs',m⟩ =>
      check_unique_l M Z.1 (check_ind_l M Z) b i s' s cs' cs ▸ m,fun m => ⟨(gen.proper _ qg).1,s,cs,m⟩⟩
  refine ⟨A,ai,(extension_ext_l f.preorder Z gen).eq_of_same_members (j A) x fun y => ?_⟩
  constructor
  · intro m
    obtain ⟨i,ia,rfl⟩ := (jf A y).mp m
    exact (law i (ai i ia)).mp ia
  · intro m
    obtain ⟨i,ii,rfl⟩ := (jf I y).mp (sub y m)
    exact (jf A (j i)).mpr ⟨i,(law i ii).mpr m,rfl⟩

#print axioms gh_kw_generic_trace
#print axioms gh_kw_extension_small_powersets
end UltimateL.Intro.RankMarker
