import UltimateL_WoodinGHUnionOrderCover

/-! Lift ordinal norms to real pairs and read uniform subcovers as relations between reals. -/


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

set_predicate GhUnionLink / ghUnionLink_m (w R H d p x y) in M using Z :=
  ⟪∃ u ∈ R, GhSplit(w,u,x,y) ∧ GhUnionSelect(w,R,H,d,p,u)⟫

def GhUnionLinkTest (w R θ H : M.Domain) : Prop :=
  ∀ {a b c d}, GhRealName (M:=M) w a → GhRealName (M:=M) w b →
    GhRealName (M:=M) w c → GhRealName (M:=M) w d →
    GhPointclass Z w R θ (fun x => GhUnionLink Z w R H (a x) (b x) (c x) (d x))

def GhUnionPairCover (w R P H : M.Domain) : Prop :=
  ∀ d, M.mem d R → ∀ η F, GhUnionRanking Z w R P d η F →
    ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧
      ∃ y, M.mem y R ∧ Rd_entry_d x y A) →
      ∃ p, M.mem p R ∧ (∀ x y, M.mem x R → M.mem y R → GhUnionLink Z w R H d p x y → Rd_entry_d x y A) ∧
        ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F ∧ ∃ y, M.mem y R ∧ GhUnionLink Z w R H d p x y

include real in
set_option maxHeartbeats 4400000 in
theorem gh_union_order_lift (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P)) :
    ∃ Q, GhUnionTriple Z w R θ (GhUnionOrder Z w R Q) ∧
      ∀ d, M.mem d R → ∀ η F G, GhUnionRanking Z w R P d η F →
        GhLiftedRank Z w R η F G → GhUnionRanking Z w R Q d η G := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {v} (h : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K h)
  have rf v (h : M.mem v R) := fn0_of_function_l K ((real.2 v).mp h)
  obtainₛ Q,_qr,read := ⟪d,u ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,u,x,y) ∧
    ∃ a ∈ R, ∃ b ∈ R, ∃ e ∈ R, ∃ h ∈ R, GhSplit(w,x,a,e) ∧ GhSplit(w,y,b,h) ∧
      GhUnionOrder(w,R,P,d,a,b)⟫ using J
  have law d x y (dr : M.mem d R) (xr : M.mem x R) (yr : M.mem y R) :
      GhUnionOrder Z w R Q d x y ↔ GhUnionOrder Z w R P d (l x) (l y) := by
    have xf := rf x xr
    have yf := rf y yr
    constructor
    · rintro ⟨u,_,sp,du⟩
      obtain ⟨_,_,x',_,y',_,sp',a,_,b,_,e,_,h,_,sa,sb,ord⟩ := (read d u).mp du
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ xf) sa
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl _ yf) sb
      exact ord
    intro ord
    obtain ⟨u,ur,sp⟩ := gh_split_pair Z real xr yr
    exact ⟨u,ur,sp,(read _ _).mpr ⟨dr,ur,x,xr,y,yr,sp,_,rr (co.1.2.2 _ xf),_,rr (co.1.2.2 _ yf),
      _,rr (co.2.1.2.2 _ xf),_,rr (co.2.1.2.2 _ yf),spl _ xf,spl _ yf,ord⟩⟩
  refine ⟨Q,?_,?_⟩
  · intro d x y nd nx ny
    apply gh_pc_congr Z (cmp nd (gh_real_comp Z real co.1 nx) (gh_real_comp Z real co.1 ny))
    exact fun s sf => (law _ _ _ (rr (nd.2.2 s sf)) (rr (nx.2.2 s sf)) (rr (ny.2.2 s sf))).symm
  intro d dr η F G rank lift
  refine ⟨rank.1,lift.1,lift.2.1,?_⟩
  intro x xr y yr
  have readLeft s (sr : M.mem s R) := lift.2.2 s _ _ sr (rr (co.1.2.2 _ (rf s sr)))
    (rr (co.2.1.2.2 _ (rf s sr))) (spl _ (rf s sr))
  obtain ⟨i,_,xi⟩ := lift.1.2.2 x xr
  obtain ⟨j,_,yj⟩ := lift.1.2.2 y yr
  exact (law d x y dr xr yr).trans ((gh_union_order_read Z rank ((readLeft x xr i).mp xi)
    ((readLeft y yr j).mp yj)).trans (gh_union_less_iff Z lift.1 xi yj).symm)

include real ad dc th in
set_option maxHeartbeats 3600000 in
theorem gh_union_pair_cover (cmp : GhUnionTriple Z w R θ (GhUnionOrder Z w R P)) :
    ∃ H, GhUnionLinkTest Z w R θ H ∧ GhUnionPairCover Z w R P H := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨Q,qc,qr⟩ := gh_union_order_lift Z real @cmp
  obtain ⟨H,sel,cover⟩ := gh_union_order_covering Z real ad dc th @qc
  refine ⟨H,?_,?_⟩
  · intro d p x y nd np nx ny
    unfold GhUnionLink
    apply gh_pc_ex Z real ad dc th co
    have pc := gh_pc_split Z real ad dc th co spl (gh_pc_unconditional_top Z real ad dc th)
      co.2.1 (gh_real_comp Z real nx co.1) (gh_real_comp Z real ny co.1)
    exact gh_pc_and Z real ad dc th pc
      (sel (gh_real_comp Z real nd co.1) (gh_real_comp Z real np co.1) co.2.1)
  intro d dr η F rank A hits
  obtain ⟨G,lift⟩ := gh_rank_lift Z real co spl rank.2.1 rank.2.2.1
  obtainₛ B,law := ⟪u ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,u,x,y) ∧ rd_entry0_sat_l(x,y,A)⟫
  have all i (ie : M.mem i η) : ∃ u, M.mem u R ∧ M.mem u B ∧ Rd_entry_d u i G := by
    obtain ⟨x,xr,xi,y,yr,xy⟩ := hits i ie
    obtain ⟨u,ur,sp⟩ := gh_split_pair Z real xr yr
    exact ⟨u,ur,(law _).mpr ⟨ur,x,xr,y,yr,sp,xy⟩,(lift.2.2 u x y ur xr yr sp i).mpr xi⟩
  obtain ⟨p,pr,safe,meet⟩ := cover d dr η G (qr _ dr _ _ _ rank lift) B all
  refine ⟨p,pr,?_,?_⟩
  · rintro x y _ _ ⟨u,ur,sp,hit⟩
    obtain ⟨_,x',_,y',_,sp',xy⟩ := (law _).mp (safe u ur hit)
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
    exact xy
  intro i ie
  obtain ⟨u,ur,hit,ui⟩ := meet _ ie
  obtain ⟨_,x,xr,y,yr,sp,_⟩ := (law _).mp (safe u ur hit)
  exact ⟨x,xr,(lift.2.2 u x y ur xr yr sp i).mp ui,y,yr,u,ur,sp,hit⟩

#print axioms gh_union_order_lift
#print axioms gh_union_pair_cover
end UltimateL.Intro.RankMarker
