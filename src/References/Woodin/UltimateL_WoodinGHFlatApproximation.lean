import UltimateL_WoodinGHFlatStepTranslation
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G : M.Domain}

/- Even if the codomain C is a much later stage, evaluation using
only constants from B takes values in any rud-closed carrier containing
the seed and those constants. -/
include Z in
theorem gh_flat_local_range (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (rc : Rd_closed_d U) (seed : ∀ t x, Rd_entry_d t x F → M.mem x U)
    (stages : ∀ i X, M.mem i B → Relative.Ja_value_d S i X → M.mem X U) :
    ∀ p x, Rd_entry_d p x D → M.mem x U := by
  obtainₛ W,un := ⟪R ∪ U⟫
  obtainₛ Q,_rel,qr := ⟪p,x ∈ W | p ∈ R ∧ x ∈ U⟫ using J
  have cl : GhFlatClosed (M:=M) w R z f g S F B C Q := by
    rintro p pr x _ ⟨i,_,t,_,_,body⟩
    have xu : M.mem x U := by
      rcases body with ⟨_,tx⟩|⟨_,j,jb,_,jx⟩|⟨k,_,_,a,_,s,_,b,_,c,_,_,_,u,v,r,au,bv,cr,op⟩
      · exact seed _ _ tx
      · exact stages _ _ jb jx
      · exact rc k u v r ((qr _ _).mp au).2.2.2 ((qr _ _).mp bv).2.2.2
          ((qr _ _).mp cr).2.2.2 x op
    exact (qr p x).mpr ⟨(un _).mpr (.inl pr),(un _).mpr (.inr xu),pr,xu⟩
  exact fun p x h => ((qr _ _).mp (((table p x).mp h).2.2 Q cl)).2.2.2

/- Internal finite approximations in the local chart. Each approximation
is readable there, no simultaneous sequence of witnesses for readability
is used. The construction uses full DC only on subsets of D. -/
include real ad dc th idx in
set_option maxHeartbeats 2800000 in
theorem gh_flat_approximants_of_match (ez : ∀ v, ¬ M.mem v z)
    (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (chart : GhNativeAt Z w R θ f g U H) (uc : M.MemberSubset U C)
    (base : GhBinaryTest Z w R θ (GhChartMatch (M:=M) F H))
    (leaf : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H))
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U) :
    ∃ V L, M.IsSetFunctionFromTo J L w V ∧
      (∀ G, M.mem G V → GhFlatSub (M:=M) G D ∧ GhFlatReadable Z w R θ f g G H) ∧
      ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j G' L →
        ∀ p x, Rd_entry_d p x G' ↔ Rd_entry_d p x G ∨
          (M.mem p R ∧ M.mem x C ∧ GhFlatStep (M:=M) w R z f g S F B G p x) := by
  obtain ⟨V₀,pow⟩ := ZF.exists_powerSet Z D
  obtainₛ V,vr := ⟪G ∈ V₀ | (∀ p x, rd_entry0_sat_l(p,x,G) → rd_entry0_sat_l(p,x,D)) ∧
    GhFlatReadable(w,R,θ,f,g,G,H)⟫
  obtainₛ RelA,_rel,read := ⟪G,A ∈ V | ∀ p x, rd_entry0_sat_l(p,x,A) ↔ rd_entry0_sat_l(p,x,G) ∨
    (p ∈ R ∧ x ∈ C ∧ GhFlatStep(w,R,z,f,g,S,F,B,G,p,x))⟫ using J
  have zv : M.mem z V := by
    have no p x : ¬ Rd_entry_d p x z := fun ⟨t,_,tz⟩ => ez _ tz
    refine (vr z).mpr ⟨(pow z).mpr (fun t tz => (ez _ tz).elim),fun p x h => (no p x h).elim,?_⟩
    apply gh_flat_pack Z real ad dc th idx
    intro p q _ _
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_unconditional_top Z real ad dc th))
    intro x _
    exact ⟨fun h => (h trivial).elim,fun ⟨y,py,_⟩ => (no _ _ py).elim⟩
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z chart
  obtainₛ W,un := ⟪R ∪ C⟫
  have serial G (gv : M.mem G V) : ∃ A, M.mem A V ∧ Rd_entry_d G A RelA := by
    obtain ⟨_,gd,pc⟩ := (vr G).mp gv
    obtainₛ A,ar,ab := ⟪p,x ∈ W | rd_entry0_sat_l(p,x,G) ∨
      (p ∈ R ∧ x ∈ C ∧ GhFlatStep(w,R,z,f,g,S,F,B,G,p,x))⟫ using J
    have law p x : Rd_entry_d p x A ↔ Rd_entry_d p x G ∨
        (M.mem p R ∧ M.mem x C ∧ GhFlatStep (M:=M) w R z f g S F B G p x) := by
      refine (ab p x).trans ⟨fun h => h.2.2,fun h => ?_⟩
      have dom : M.mem p R ∧ M.mem x C := by
        rcases h with px|⟨pr,xc,_⟩
        · have hit := (table p x).mp (gd _ _ px)
          exact ⟨hit.1,hit.2.1⟩
        · exact ⟨pr,xc⟩
      exact ⟨(un _).mpr (.inl dom.1),(un _).mpr (.inr dom.2),h⟩
    have incl : GhFlatSub (M:=M) A D := by
      intro p x px
      rcases (law p x).mp px with old|⟨pr,xc,st⟩
      · exact gd _ _ old
      · exact gh_flat_table_closed table p pr x xc (gh_flat_step_mono (fun _ => id) gd st)
    have av : M.mem A V := by
      refine (vr A).mpr ⟨(pow A).mpr ?_,incl,?_⟩
      · intro t ta
        obtain ⟨p,x,k⟩ := ar.1 _ ta
        obtain ⟨s,k',sd⟩ := incl p x ⟨t,k,ta⟩
        exact kpair_unique_l M Z.1 k' k ▸ sd
      · have old : GhBinaryTest Z w R θ (GhChartMatch (M:=M) G H) := by
          intro a b na nb; exact gh_flat_unpack Z real ad dc th pc na nb
        apply gh_flat_pack Z real ad dc th idx
        intro p q pn qn
        apply gh_pc_congr Z (gh_pc_or Z real ad dc th (old pn qn)
          (gh_flat_step_pc_of_match Z real ad dc th idx chart @base @leaf (fun a x ax => sub _ _ (gd a x ax)) @old pn qn))
        intro x xf
        constructor
        · rintro (⟨y,py,qy⟩|⟨y,st,qy⟩)
          · exact ⟨y,(law _ _).mpr (.inl py),qy⟩
          · exact ⟨y,(law _ _).mpr (.inr ⟨(real.2 _).mpr (fn0_function_l K (pn.2.2 _ xf)),
              uc _ (wc.function.bound_l qy).2,st⟩),qy⟩
        · rintro ⟨y,py,qy⟩
          rcases (law _ _).mp py with old|⟨_,_,s⟩
          · exact .inl ⟨y,old,qy⟩
          · exact .inr ⟨y,s,qy⟩
    exact ⟨A,av,(read _ _).mpr ⟨gv,av,law⟩⟩
  obtain ⟨L,lf,_,step⟩ := dc V RelA z zv serial
  exact ⟨V,L,lf,fun G gv => ((vr G).mp gv).2,fun i j G A sj ig ja =>
    ((read G A).mp (step i j G A sj ig ja)).2.2⟩

include real ad dc th idx in
set_option maxHeartbeats 2800000 in
theorem gh_flat_approximants (ez : ∀ v, ¬ M.mem v z)
    (table : GhFlatTable (M:=M) w R z f g S F B C D)
    (chart : GhNativeAt Z w R θ f g U H) (uc : M.MemberSubset U C)
    (base : GhStageLift Z w R θ f g F H)
    (leaf : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H))
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U) :
    ∃ V L, M.IsSetFunctionFromTo J L w V ∧
      (∀ G, M.mem G V → GhFlatSub (M:=M) G D ∧ GhFlatReadable Z w R θ f g G H) ∧
      ∀ i j G G', M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j G' L →
        ∀ p x, Rd_entry_d p x G' ↔ Rd_entry_d p x G ∨
          (M.mem p R ∧ M.mem x C ∧ GhFlatStep (M:=M) w R z f g S F B G p x) := by
  have b : GhBinaryTest Z w R θ (GhChartMatch (M:=M) F H) := by
    intro a t na nt; exact gh_stage_chart_match Z real ad dc th chart base na nt
  exact gh_flat_approximants_of_match Z real ad dc th idx ez table chart uc @b @leaf sub

#print axioms gh_flat_local_range
#print axioms gh_flat_approximants
end UltimateL.Intro.RankMarker
