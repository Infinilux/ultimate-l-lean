import UltimateL_WoodinGHThinRows

/-! A single well-founded subtree along x suffices to lift the
global finite measures to a measure supported on branches over x.
No definability of the chosen subtree is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q T κ F p I C L D H x W G S : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal P) (pk : M.mem P κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q H κ s X)
  (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q H κ F p s f)

variable (along : GhAlong (M := M) ω P Q T F x) (data : GhAssignments Z ω κ p I L D)
  (tree : Tree_d H T) (xf : Fn0_d ω ω x)

include hw wk reg weak ord pk index tab alpha sources maps along data tree xf in
set_option maxHeartbeats 700000 in
theorem gh_thin_projects {A R X f Y V n s U : M.Domain}
    (stage : GhStage (M := M) ω P Q T κ ω x A R X)
    (ys : Rq_words_d ω p Y) (ff : Fn0_d X Y f)
    (code : GhEncoder (M := M) ω P κ F p ω x A X f)
    (image : GhClubImage (M := M) κ X Y f V) (v : Maximal_d (ℳ := M) Y V)
    (nw : M.mem n ω) (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (row : GhClubRow (M := M) ω κ p L D s U) : Rq_project_at_d p n ω U V := by
  obtain ⟨B,bw,u,_⟩ := gh_club_row_measure Z hw wk reg data sf row
  obtain ⟨m,_,J₀,t,B',sm,sa,st,bw',left⟩ := row
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain rfl := Z.1.eq_of_same_members B B' fun a => (bw a).trans (bw' a).symm
  obtain ⟨_,i,_,si,A₀,R₀,full⟩ := (sources s J₀).mp sa
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K si).2.1
  have ow := hw.isOrdinal K
  have sub := ow.transitive.memberSubset nw
  obtain ⟨t',_,enc⟩ := gh_encoder Z wk index tab alpha sf sub (ow.mem nw) full.2.2 bw
  obtain rfl := gh_stage_map Z full sf ((maps s t).mp st).2 enc
  obtain ⟨E,W₀,J₁,h⟩ := gh_stage Z hw P Q T κ s sub
  obtain ⟨g,gf,res⟩ := gh_encoder Z wk index tab alpha sf sub (ow.mem nw) h.2.2 bw
  obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw sub h.1 reg.isCardinal.1 wk pk
  have order := gh_carrier_finite_order Z hw ord h.1 nw h.2.1
  obtain ⟨N,im,maxN,_⟩ := gh_image_measure Z hw wk reg
    (gh_small_correct_rich Z hw wk reg vk small order h.2.2)
    (gh_weak_all_colors Z hw wk reg weak vk small order h.2.2) gf
  have eq := gh_thin_image Z hw tab along nw sf sx tree.1 full h enc res gf left im u maxN
  subst N
  apply gh_image_projects Z ff sub bw ys im image u v
  intro c _ a ax ac b ab
  obtain ⟨ea,same⟩ := gh_carrier_cut Z stage.1 (ow.mem nw) sub xf sf sx h.1
  obtain ⟨l,gl,lc,values⟩ := gh_restrict_correct Z stage.2.1 h.2.1 ea ((stage.2.2 a).mp ax) ac
  have lb := (h.2.2 l).mpr gl
  obtain ⟨r,rb,lr⟩ := gf.2.1 l lb
  exact ⟨l,r,lb,lc,lr,rb,gh_encoding_restrict Z ((gh_encoder_read Z code).mp ab).2
    sub sx same values ((gh_encoder_read Z res).mp lr).2⟩


include hw wk reg weak ord pk index tab alpha sources maps along data tree xf in
set_option maxHeartbeats 800000 in
theorem gh_thin_lift {E N : M.Domain} (pair : M.IsCartesianProduct J Q ω P)
    (space : Fseq_space_d J ω Q H) (prod : M.IsCartesianProduct J W ω p)
    (words : Fseq_space_d J ω W G) (label : GhLabelTree (M := M) ω P κ Q H F p W G S)
    (no : ¬ Tp_projection_d J ω ω Q H T x)
    (table : ∀ s U, Rd_entry_d s U E ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L D s U)
    (read : ∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x E n U) :
    Tp_projection_d J ω ω W G S x ∧ Nonempty (GhFullBranchLift ω p W G S x N κ) := by
  have refl : M.MemberSubset ω ω := fun _ h => h
  obtain ⟨A,R,X,h⟩ := gh_stage Z hw P Q T κ x refl
  have order := gh_carrier_branch_order Z hw ord pair space tree xf no h.1 h.2.1
  obtain ⟨ν,vk,small⟩ := gh_carrier_small Z hw refl h.1 reg.isCardinal.1 wk pk
  obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J ω p
  have ys' := (rq_words_l Z).mpr ys
  obtain ⟨f,ff,code⟩ := gh_encoder Z wk index tab alpha xf refl (hw.isOrdinal K) h.2.2 ys'
  have rich := gh_small_correct_rich Z hw wk reg vk small order h.2.2
  obtain ⟨V,image,ultra,comp⟩ := gh_image_measure Z hw wk reg rich
    (gh_weak_all_colors Z hw wk reg weak vk small order h.2.2) ff
  have good a b (ab : Rd_entry_d a b f) :
      ∃ q, Fn0_d ω W q ∧ Branch_d G S q ∧ Td_zip_d x b q := by
    obtain ⟨ax,enc⟩ := (gh_encoder_read Z code).mp ab
    obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z prod xf enc.1
    have run := gh_encoding_run Z hw reg.isCardinal.1 tab h.1 h.2.1 ((h.2.2 a).mp ax) enc xf
      refl (hw.isOrdinal K) space tree
    refine ⟨q,qf,(gh_label_branch Z hw words label xf enc.1 qf zip).mpr ?_,zip⟩
    intro n m s u U U' y z suc sf sx uf ux su uv ny mz _
    exact run n m s u U U' y z suc sf sx uf ux su uv ny mz
      (along m u U' (enc.1.bound_l mz).1 uf ux uv)
  constructor
  · obtain ⟨a,ha,_⟩ := rich κ (oc_self_club_l reg.isLimitOrdinal)
    obtain ⟨b,hb,ab⟩ := ff.2.1 a ha
    obtain ⟨q,qf,br,zip⟩ := good a b ab
    exact (tp_zip_branch_l Z prod xf).mpr ⟨b,q,(ys' b).mp hb,qf,zip,br⟩
  refine ⟨⟨⟨Y,V,ys',ultra,comp,?_⟩,?_⟩⟩
  · intro n U nu
    obtain ⟨nw,s,sn,sx,su⟩ := (read n U).mp nu
    exact gh_thin_projects Z hw wk reg weak ord pk index tab alpha sources maps along data tree xf
      h ys' ff code image ultra nw sn sx ((table s U).mp su).2
  · obtainₛ B,law := ⟪b ∈ Y | ∃ a, rd_entry0_sat_l(a,b,f)⟫
    refine ⟨B,(image B).mpr ⟨fun b hb => ((law b).mp hb).1,κ,oc_self_club_l reg.isLimitOrdinal,
      fun a _ _ b ab => (law b).mpr ⟨(ff.bound_l ab).2,a,ab⟩⟩,?_⟩
    intro b hb
    obtain ⟨_,a,ab⟩ := (law b).mp hb
    exact good a b ab

#print axioms gh_thin_projects
#print axioms gh_thin_lift
end UltimateL.Intro.RankMarker
