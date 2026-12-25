import UltimateL_WoodinSTFibreOrder

/-! The actual quotient comparison on two arbitrary codes is a real
formula over just three relations: relative constructibility, the
local ordinal comparison, and the strategy ranges. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S D μ κ z W V H γ q C P c i e j f g F u v : M.Domain}

def GhSTConeLt (R S P C c i e j : M.Domain) : Prop :=
  ∃ r, M.mem r R ∧ ∀ t, M.mem t R → GhSIn S t r →
    GhSTLower (M:=M) R S P C c i e j t

set_option maxHeartbeats 1700000 in
theorem gh_st_cone_order (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (rows : GhSTLocalRows (M:=M) w S R V P) (ir : M.mem i R) (jr : M.mem j R)
    (fh : M.mem f H) (gh : M.mem g H)
    (left : GhSTReads (M:=M) S R D C P c i f) (right : GhSTReads (M:=M) S R D C P e j g) :
    GhRankModLt (M:=M) D μ f g ↔ GhSTConeLt (M:=M) R S P C c i e j := by
  have law t (tr : M.mem t R) d (dt : GhSDegree S R t d) :
      GhRankModPoint (M:=M) D f g d ↔ GhSTLower (M:=M) R S P C c i e j t := by
    have dd := (degrees d).mpr ⟨t,tr,dt⟩
    obtain ⟨Y,_,dY⟩ := prod.bounds.functions.2.1 d dd
    exact gh_st_fibre_order Z rows ir jr tr dt dd dY (prod.small _ _ dY).1 left right
      ((prod.family f).mp fh).1 ((prod.family g).mp gh).1
  constructor
  · rintro ⟨B,bu,less⟩
    obtain ⟨_,r,rr,base⟩ := (mu B).mp bu
    refine ⟨r,rr,?_⟩
    intro t tr rt
    obtain ⟨d,dt⟩ := gh_s_degree_exists Z S R t
    exact (law t tr _ dt).mp (less d (base d ((degrees d).mpr ⟨t,tr,dt⟩)
      ((dt r).mpr ⟨rr,rt⟩)))
  rintro ⟨r,rr,big⟩
  obtain ⟨B,bu,base⟩ := gh_s_cone_basic Z mu rr
  refine ⟨B,bu,?_⟩
  intro d db
  obtain ⟨dd,rd⟩ := (base d).mp db
  obtain ⟨t,tr,dt⟩ := (degrees d).mp dd
  exact (law t tr _ dt).mpr (big t tr ((dt r).mp rd).2)

set_option maxHeartbeats 1800000 in
theorem gh_st_product_order (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D μ)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (rows : GhSTLocalRows (M:=M) w S R V P) (codes : GhSTRealProduct Z w S R D C P H γ q F)
    (ur : M.mem u R) (vr : M.mem v R) (ir : M.mem i R) (jr : M.mem j R)
    (us : GhSplit Z w u c i) (vs : GhSplit Z w v e j) :
    GhRankLt (M:=M) γ F u v ↔ GhSTConeLt (M:=M) R S P C c i e j := by
  obtain ⟨f,fh,left⟩ := gh_st_reader_exists Z degrees ultra prod rows C c ir
  obtain ⟨g,gh,right⟩ := gh_st_reader_exists Z degrees ultra prod rows C e jr
  have readL := codes.2.2 u c i f ur us fh left
  have readR := codes.2.2 v e j g vr vs gh right
  refine Iff.trans ?_ (gh_st_cone_order Z degrees mu prod rows ir jr fh gh left right)
  constructor
  · rintro ⟨a,_,ua,b,_,vb,ab⟩
    exact (prod.ordinal.read _ _ _ _ ((readL a).mp ua) ((readR b).mp vb)).2.mp ab
  intro lt
  obtain ⟨a,ag,fa⟩ := prod.ordinal.function.2.2 _ fh
  obtain ⟨b,bg,gb⟩ := prod.ordinal.function.2.2 _ gh
  exact ⟨a,ag,(readL a).mpr fa,b,bg,(readR b).mpr gb,(prod.ordinal.read _ _ _ _ fa gb).2.mpr lt⟩

#print axioms gh_st_cone_order
#print axioms gh_st_product_order
end UltimateL.Intro.RankMarker
