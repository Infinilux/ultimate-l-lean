import UltimateL_WoodinGHUnionOrderStep

/-! One SCS relation supplies subcovers for every ordinal norm in an SCS family. The code stays fixed along all program edges. -/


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

def GhUnionCovering (w R P H : M.Domain) : Prop :=
  ∀ d, M.mem d R → ∀ η F, GhUnionRanking Z w R P d η F →
    ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
      ∃ p, M.mem p R ∧ (∀ x, M.mem x R → GhUnionSelect Z w R H d p x → M.mem x A) ∧
        ∀ i, M.mem i η → ∃ x, M.mem x R ∧ GhUnionSelect Z w R H d p x ∧ Rd_entry_d x i F

include real ad dc th in
set_option maxHeartbeats 5500000 in
theorem gh_union_order_covering (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P)) :
    ∃ H, GhUnionTriple Z w R θ (GhUnionSelect Z w R H) ∧ GhUnionCovering Z w R P H := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  obtain ⟨L,resp,ev⟩ := gh_pc_responses Z real ad dc th top
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  have rr {v} (h : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K h)
  obtainₛ D,_dr,base := ⟪x,y ∈ R | ∃ d ∈ R, ∃ p ∈ R, GhSplit(w,x,d,p) ∧ GhEmit(w,R,a,p,y)⟫ using J
  obtainₛ E,_er,edge := ⟪x,y ∈ R | ∃ d ∈ R, ∃ p ∈ R, ∃ q ∈ R,
    GhSplit(w,x,d,p) ∧ GhSplit(w,y,d,q) ∧ GhUnionStep(w,R,P,L,a,b,t,u,d,p,q)⟫ using J
  have bp : GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y D) := by
    intro v h nv nh
    have em := gh_pc_emit Z real ad dc th co spl top a (gh_real_comp Z real co.2.1 nv) nh
    apply gh_pc_congr Z em
    intro x xf
    have vf := nv.2.2 x xf
    refine ⟨fun hit => (base _ _).mpr ⟨rr vf,rr (nh.2.2 x xf),_,rr (co.1.2.2 _ vf),
      _,rr (co.2.1.2.2 _ vf),spl _ vf,hit⟩,?_⟩
    intro hit
    obtain ⟨_,_,d,_,p,_,sp,emit⟩ := (base _ _).mp hit
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ vf) sp
    exact emit
  have ep : GhBinaryTest Z w R θ (fun x y => Rd_entry_d x y E) := by
    intro v h nv nh
    have dx := gh_real_comp Z real co.1 nv
    have dy := gh_real_comp Z real co.1 nh
    have eq := gh_pc_eq Z real ad dc th top dx dy
    have step := gh_union_step_test Z real ad dc th @cmp @ev a b t u dx
      (gh_real_comp Z real co.2.1 nv) (gh_real_comp Z real co.2.1 nh)
    apply gh_pc_congr Z (gh_pc_and Z real ad dc th eq step)
    intro x xf
    have vf := nv.2.2 x xf
    have hf := nh.2.2 x xf
    constructor
    · rintro ⟨e,hit⟩
      change l (v x) = l (h x) at e
      have sp : GhSplit Z w (h x) (l (v x)) (r (h x)) := by rw [e]; exact spl _ hf
      exact (edge _ _).mpr ⟨rr vf,rr hf,_,rr (co.1.2.2 _ vf),_,rr (co.2.1.2.2 _ vf),
        _,rr (co.2.1.2.2 _ hf),spl _ vf,sp,hit⟩
    intro hit
    obtain ⟨_,_,d,_,p,_,q,_,xp,yq,g⟩ := (edge _ _).mp hit
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ vf) xp
    obtain ⟨e,rfl⟩ := gh_split_eq Z real.1 (spl _ hf) yq
    exact ⟨e.symm,g⟩
  obtain ⟨H,law,ph⟩ := gh_pc_program_rows Z real ad dc th co top @bp @ep
  refine ⟨H,gh_union_select_test Z real ad dc th @ph,?_⟩
  intro d dr η F rank A hit
  obtainₛ U,_ur,read := ⟪p,y ∈ R | GhUnionSelect(w,R,H,d,p,y)⟫ using J
  have prog : GhPrograms Z w R η F L a b t u U := by
    intro p y pr yr
    constructor
    · intro py
      obtain ⟨_,_,x,xr,xp,xy⟩ := (read _ _).mp py
      rcases (law x y xr yr).mp xy with emit|⟨z,zr,xz,zy⟩
      · obtain ⟨_,_,d',_,p',_,sp,h⟩ := (base _ _).mp emit
        obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 xp sp
        exact .inl h
      obtain ⟨_,_,d',_,p',_,q,qr,sp,zq,go⟩ := (edge _ _).mp xz
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 xp sp
      exact .inr ⟨q,qr,(gh_union_step_go Z rank).mp go,(read _ _).mpr ⟨qr,yr,z,zr,zq,zy⟩⟩
    intro h
    obtain ⟨x,xr,xp⟩ := gh_split_pair Z real dr pr
    refine (read _ _).mpr ⟨pr,yr,x,xr,xp,(law x y xr yr).mpr ?_⟩
    rcases h with emit|⟨q,qr,go,qy⟩
    · exact .inl ((base x y).mpr ⟨xr,yr,d,dr,p,pr,xp,emit⟩)
    obtain ⟨_,_,z,zr,zq,zy⟩ := (read _ _).mp qy
    exact .inr ⟨z,zr,(edge _ _).mpr ⟨xr,zr,d,dr,p,pr,q,qr,xp,zq,
      (gh_union_step_go Z rank).mpr go⟩,zy⟩
  have ops := gh_program_ops Z real tags resp prog rank.1 rank.2.1.1.2 rank.2.2.1
  obtain ⟨p,pr,safe,meets⟩ := gh_cover_of_ops Z real rank.1 ops hit ad
  refine ⟨p,pr,fun x xr h => safe _ xr ((read p x).mpr ⟨pr,xr,h⟩),?_⟩
  intro i ie
  obtain ⟨x,xr,px,xi⟩ := meets i ie
  exact ⟨x,xr,((read _ _).mp px).2.2,xi⟩

#print axioms gh_union_order_covering
end UltimateL.Intro.RankMarker
