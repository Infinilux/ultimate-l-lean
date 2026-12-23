import UltimateL_WoodinGHUnionMapRead

/-! Read every Wadge degree up to a fixed SCS set by a single SCS norm. Collapse extra codes to the endpoint. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

set_predicate GhUnionCap / ghUnionCap_m (ρ i k) in M using Z.1 :=
  ⟪(i ∈ ρ ∧ GhEqual(k,i)) ∨ (i ∉ ρ ∧ GhEqual(k,ρ))⟫

include Z in
theorem gh_union_cap_compare (ro : M.IsOrdinal ρ) (jo : M.IsOrdinal j)
    (a : GhUnionCap (M:=M) ρ i k) (b : GhUnionCap (M:=M) ρ j n) :
    (M.mem i ρ ∧ M.mem i j) ↔ M.mem k n := by
  change (M.mem i ρ ∧ k=i) ∨ (¬ M.mem i ρ ∧ k=ρ) at a
  change (M.mem j ρ ∧ n=j) ∨ (¬ M.mem j ρ ∧ n=ρ) at b
  rcases a with ⟨ir,rfl⟩|⟨ni,rfl⟩
  · rcases b with ⟨_,rfl⟩|⟨nj,rfl⟩
    · exact and_iff_right ir
    exact iff_of_true ⟨ir,gh_union_raise Z jo ro nj ir⟩ ir
  refine iff_of_false (fun h => ni h.1) ?_
  rcases b with ⟨jr,eq⟩|⟨_,eq⟩
  · subst n
    exact fun rj => KP.mem_irrefl_d K _ (ro.transitive _ jr _ rj)
  subst n
  exact KP.mem_irrefl_d K _

include real idx ad dc th un in
set_option maxHeartbeats 4600000 in
theorem gh_union_wadge_height (height : GhUnionHeight (M:=M) U δ)
    (rw : RankedWadge (D:=M) w R Q α G) (hb : Rd_entry_d B ρ G) (pres : GhPresented Z w R θ B) :
    M.mem ρ δ := by
  obtain ⟨pow,oa,gn,all,compare⟩ := rw
  obtain ⟨bp,ra⟩ := gn.bound_l hb
  have ro := oa.mem ra
  have gf := fn0_function_l K gn
  obtain ⟨η,oe,su⟩ := KP.ordinal_successor_l K ro
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨P,ep,codes⟩ := gh_union_signed_codes Z real ad dc th space pres
  obtain ⟨L,resp,total,ev⟩ := gh_union_total_responses Z real ad dc th
  have subset {a A} (cell : GhIndexCell (M:=M) R P a A) : M.mem A Q :=
    (pow A).mpr (fun _ h => ((cell _).mp h).1)
  have rep A (aq : M.mem A Q) (red : Reduces (M:=M) w R A B) :
      ∃ a, M.mem a R ∧ GhIndexCell (M:=M) R P a A := by
    have ar := (pow A).mp aq
    obtain ⟨a,ra',law⟩ := codes _ ((gh_signed_iff_either_reduces Z real space ar).mpr (.inl red))
    exact ⟨a,ra',fun x => ⟨fun h => ⟨ar _ h,(law _ (ar _ h)).mpr h⟩,
      fun h => (law _ h.1).mp h.2⟩⟩
  obtain ⟨b,br,cb⟩ := rep _ bp (reduces_refl Z real)
  obtainₛ (point) F,ff,read := ⟪a ∈ R ↦ k ∈ η | ∃ A, GhIndexCell(R,P,a,A) ∧
    ∃ i, rd_entry0_sat_l(A,i,G) ∧ GhUnionCap(ρ,i,k)⟫ using J
  case value =>
    intro a _
    obtain ⟨A,ca⟩ := gh_index_cell Z R P a
    obtain ⟨i,_,ai⟩ := gn.2.1 A (subset ca)
    obtain ⟨k,ke,ik⟩ : ∃ k, M.mem k η ∧ GhUnionCap (M:=M) ρ i k := by
      by_cases ir : M.mem i ρ
      · exact ⟨i,(su i).mpr (.inl ir),.inl ⟨ir,rfl⟩⟩
      exact ⟨ρ,su.predecessor_mem,.inr ⟨ir,rfl⟩⟩
    refine ⟨k,ke,⟨A,ca,i,ai,ik⟩,?_⟩
    rintro j ⟨C,cc,l,cl,lj⟩
    obtain rfl := Z.1.eq_of_same_members A C fun x => (ca x).trans (cc x).symm
    obtain rfl := gf.1.2 _ _ _ ai cl
    rcases ik with ⟨h,e⟩|⟨h,e⟩
    · exact e.trans (lj.resolve_right (fun t => t.1 h)).2.symm
    exact e.trans (lj.resolve_left (fun t => h t.1)).2.symm
  have onto : M.IsSetSurjectiveOnto J F R η := by
    intro k ke
    rcases (su k).mp ke with kr|eq
    · obtain ⟨A,aq,ak⟩ := all k (oa.transitive _ ra k kr)
      have lt := (compare _ aq _ bp _ (gn.bound_l ak).2 _ ra ak hb).mpr kr
      obtain ⟨a,ar,ca⟩ := rep _ aq lt.1
      exact ⟨a,ar,(read _ _).mpr ⟨ar,A,ca,k,ak,.inl ⟨kr,rfl⟩⟩⟩
    exact ⟨b,br,(read _ _).mpr ⟨br,B,cb,ρ,hb,.inr ⟨KP.mem_irrefl_d K ρ,Z.1.eq_of_same_members _ _ eq⟩⟩⟩
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  let lt := GhUnionStrict (M:=M) w R L P
  have test : GhBinaryTest Z w R θ lt := gh_union_strict_pc Z real ad dc th @ev @ep
  have low := gh_pc_pin_real Z real ad dc th co br lt (test co.1 co.2.1)
  have pc : GhBinaryTest Z w R θ (fun x y => lt x b ∧ lt x y) := by
    intro x y nx ny
    exact gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th nx low) (test nx ny)
  refine (height _).mpr ⟨(un _).mpr ⟨η,su.predecessor_mem,?_⟩,ro⟩
  apply gh_union_of_binary Z real idx ad dc th oe.transitive ff onto
    (test:=fun x y => lt x b ∧ lt x y) @pc
  intro x y k n xk yn
  obtain ⟨_,A,ca,i,ai,ik⟩ := (read _ _).mp xk
  obtain ⟨_,C,cc,j,cj,jn⟩ := (read _ _).mp yn
  obtain ⟨aq,ia⟩ := gn.bound_l ai
  obtain ⟨cq,ja⟩ := gn.bound_l cj
  have ab := (gh_union_strict_iff Z resp total ca cb).trans (compare _ aq _ bp _ ia _ ra ai hb)
  have ac := (gh_union_strict_iff Z resp total ca cc).trans (compare _ aq _ cq _ ia _ ja ai cj)
  exact (and_congr ab ac).trans (gh_union_cap_compare Z ro (oa.mem ja) ik jn)

#print axioms gh_union_cap_compare
#print axioms gh_union_wadge_height
end UltimateL.Intro.RankMarker
