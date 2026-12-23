import UltimateL_WoodinGHUnionCone

/-! A seed with all SCS sets contains the transitive quotients and actual surjections from the reals. -/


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

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

include real idx ad dc th seed in
set_option maxHeartbeats 3300000 in
theorem gh_union_quotient_map_in_seed (contains : ∀ Y, GhTwoSuslin Z w R Y → La_d S Y)
    (q : GhSCSQuotient Z w R f g T) :
    La_d S T ∧ ∃ F, La_d S F ∧ M.IsSetFunctionFromTo J F R T ∧ M.IsSetSurjectiveOnto J F R T := by
  obtain ⟨P,F,_,D,wc,_,trees,_,read,_⟩ := (gh_parameter_carrier_iff Z real idx).mp q
  have pres := (gh_martin_two_suslin Z real ad dc th trees).1
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    gh_presented_edges_pc Z real ad dc th pres read
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  obtain ⟨Y,yp,yes⟩ := ep co.1 co.2.1
  have sy := gh_two_suslin_of_presented Z real ad dc th yp
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let R' := seed.real Z
  let Y' : N.Domain := ⟨Y,contains _ sy⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=R') real
  have ev : e.map v = w := KP.kp_omega_image_eq_l k K e.map e.inj e.full rv.1 real.1
  have up : Baire_d J (e.map v) (e.map R') := ev.symm ▸ real
  obtain ⟨C,law⟩ := gh_lift_tagged_relation Z k e (w:=v) (R:=R') (Y:=Y') up sy.1
  rw [ev] at law
  have cmp a b (ar : M.mem a R) (br : M.mem b R) :
      Rd_entry_d a b (e.map C) ↔ Rd_entry_d a b P := by
    constructor
    · intro ab
      obtain ⟨_,_,p,py,code⟩ := (law _ _).mp ab
      have pf := fn0_of_function_l K ((real.2 _).mp (sy.1 _ py))
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (split _ pf) code
      exact (yes p pf).mp py
    intro ab
    obtain ⟨p,rp,code⟩ := gh_split_pair Z real ar br
    have pf := fn0_of_function_l K ((real.2 _).mp rp)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (split _ pf) code
    exact (law _ _).mpr ⟨ar,br,p,(yes p pf).mpr ab,code⟩
  have native : Wc_map_d R (e.map C) T F := by
    refine ⟨wc.transitive,wc.function,wc.onto,?_⟩
    intro a ar x xt ax y yt
    rw [wc.equation a ar x xt ax y yt]
    exact exists_congr fun b => and_congr_right fun br => and_congr (cmp b a br ar).symm Iff.rfl
  obtain ⟨X,G,down⟩ := wc_map_exists_l W
    (image_wf_reflect_l e.map e.full (X:=R') (R:=C) (native.well_founded_l K))
  have up' := wc_image_l W.1 Z.1 e.map e.inj e.full down
  have eq : e.map X = T := up'.unique_l Z native
  have eg : e.map G = F := up'.graph_unique_l Z native
  exact ⟨eq ▸ (show La_d S (e.map X) from X.property),F,
    eg ▸ (show La_d S (e.map G) from G.property),fn0_function_l K wc.function,wc.onto⟩

include real idx ad dc th un seed in
theorem gh_union_subset_seed (contains : ∀ Y, GhTwoSuslin Z w R Y → La_d S Y)
    (xu : M.mem x U) : La_d S x := by
  obtain ⟨T,xt,q⟩ := (un x).mp xu
  have ts := (gh_union_quotient_map_in_seed Z real idx ad dc th seed contains q).1
  let V : (relativeModel Z S).Domain := ⟨T,ts⟩
  obtain ⟨y,_,rfl⟩ := (la_inner_l Z seed.transitive).full V x |>.mp xt
  exact y.property

#print axioms gh_union_quotient_map_in_seed
#print axioms gh_union_subset_seed
end UltimateL.Intro.RankMarker
