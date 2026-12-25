import UltimateL_WoodinSTPickedTest

/-! Uniformize a total relation with an ordinal tree of width
strictly below the actual SCS quotient height.  The uniformizer
is a set in the same model and its graph is a presented test.
A Suslin representation of arbitrary width is not sufficient here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ f g U ζ p A : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (un : GhSCSUniverse Z w R f g U)
    (height : GhUnionHeight (M:=M) U ζ) (card : M.IsCardinal J ζ)

include real idx ad dc th un height card in
set_option maxHeartbeats 4100000 in
theorem gh_st_short_uniform (pz : M.mem p ζ) (proj : GhOrdinaryProjection Z w p A)
    (total : ∀ x, M.mem x R → ∃ b t, M.mem b R ∧ M.mem t R ∧ GhSplit Z w t x b ∧ M.mem t A) :
    ∃ G, Fn0_d R R G ∧ GhBinaryTest Z w R θ (fun x b => Rd_entry_d x b G) ∧
      ∀ x b, Rd_entry_d x b G → ∃ t, M.mem t R ∧ GhSplit Z w t x b ∧ M.mem t A := by
  obtain ⟨Q,V,T,pair,space,tree,law⟩ := proj
  obtain ⟨η,H,_,_,_,_,_,hu,wh,ph,qh,treeH,all,branches⟩ :=
    gh_st_short_tree Z real idx ad dc th un height card pair space pz tree.1
  obtain ⟨Y,P,F,π,atls⟩ := gh_st_atlas Z real idx ad dc th un hu
  obtain ⟨l,h,clock⟩ := gh_clock_exists Z real.1
  have split : GhDigits Z w l h :=
    ⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩
  obtain ⟨I,fi,idn⟩ := fn0_identity_l K w
  have fn := fn0_function_l K fi
  have inj : M.IsSetInjectionFromTo J I w w :=
    ⟨fn,fun i j k ik jk => ((idn i k).mp ik).2.trans ((idn j k).mp jk).2.symm⟩
  have full : ∀ x, Fn0_d w w x → M.mem x H := fun _ xf => all _ ((real.2 _).mpr (fn0_function_l K xf))
  have pick c (cr : M.mem c R) : ∃ y, GhFiberPick Z w p Q T l I I c y := by
    obtain ⟨r,x,_,xr,sp,xa⟩ := total c cr
    have xf := fn0_of_function_l K ((real.2 _).mp xr)
    obtain ⟨y,branch⟩ := gh_play_branch Z pair space xf ((law x xf).mpr xa)
    obtain ⟨_,_,clock',a,_⟩ := sp
    obtain ⟨rfl,rfl⟩ := gh_digits_eq Z real.1 split clock'
    exact gh_fiber_pick Z real (card.1.mem pz) split.1 cr (I:=I)
      (fun i iw => (idn i i).mpr ⟨iw,rfl⟩) fn.1.2 inj ⟨x,y,branch,a⟩
  have out c (cr : M.mem c R) r y (sel : GhFiberPick Z w p Q T l I I c y) :
      GhSTPickedReal (M:=M) H w p Q T l h c r ↔ Re_d J h y r := by
    constructor
    · intro hit
      have rf := fn0_function_l K hit.choose_spec.2.2.1.1
      exact (gh_st_output_iff Z real.1 split.1 split.2.1 ((real.2 _).mp cr) idn full branches rf sel).mp hit
    intro read
    obtain ⟨b,bf,by'⟩ := re_exists_l J Z split.2.1 (fn0_function_l K sel.1.choose_spec.1.1)
    obtain rfl := re_unique_l J Z.1 read by'
    exact (gh_st_output_iff Z real.1 split.1 split.2.1 ((real.2 _).mp cr) idn full branches bf sel).mpr read
  obtainₛ (point) G,gf,read := ⟪c ∈ R ↦ r ∈ R | GhSTPickedReal(H,w,p,Q,T,l,h,c,r)⟫ using J
  case value =>
    intro c cr
    obtain ⟨y,sel⟩ := pick c cr
    obtain ⟨b,bf,by'⟩ := re_exists_l J Z split.2.1 (fn0_function_l K sel.1.choose_spec.1.1)
    exact ⟨b,(real.2 _).mpr bf,(out c cr b y sel).mpr by',
      fun a hit => re_unique_l J Z.1 by' ((out c cr a y sel).mp hit)⟩
  refine ⟨G,fn0_of_function_l K gf,?_,?_⟩
  · intro a b na nb
    have inside := gh_st_picked_test Z real ad dc th atls wh ph qh treeH
      (all l ((real.2 _).mpr split.1)) (all h ((real.2 _).mpr split.2.1)) all na nb
    apply gh_pc_congr Z inside
    intro t tf
    exact ((read (a t) (b t)).trans
      (and_iff_right ((real.2 _).mpr (fn0_function_l K (na.2.2 _ tf))))).symm
  intro c r selected
  obtain ⟨cr,good⟩ := (read c r).mp selected
  obtain ⟨y,sel⟩ := pick c cr
  have yr := (out c cr r y sel).mp good
  obtain ⟨t,branch,yc⟩ := sel.1
  exact ⟨y,(real.2 _).mpr (fn0_function_l K branch.1),⟨l,h,split,yc,yr⟩,
    (law y branch.1).mp (gh_play_projects_real Z real.1 pair space branch)⟩

#print axioms gh_st_short_uniform
end UltimateL.Intro.RankMarker
