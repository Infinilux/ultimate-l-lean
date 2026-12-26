import UltimateL_WoodinGHUnionJumpCheck

/-! All signed jumps through the length of a presented norm remain SCS, without assuming closure under ordinal unions. -/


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

variable (seq : M.IsRecursiveSequence J (GhJump Z w R F P d) H κ)
    (ff : M.IsSetFunctionFromTo J F R κ) (total : GhTotalResponses (M:=M) R P)
    (dr : M.mem d R) (er : M.mem e R) (ne : d ≠ e)
    (mach : GhUnionJumpRun Z w R κ F P d D)

include real ad dc th seq ff total dr er ne in
set_option maxHeartbeats 2600000 in
theorem gh_union_jump_presented (onto : M.IsSetSurjectiveOnto J F R κ)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F)) (ev : GhResponseTest Z w R θ P)
    (ik : M.mem i κ) (ix : Rd_entry_d i X H) : GhPresented Z w R θ X := by
  obtain ⟨D,test,run⟩ := gh_union_jump_run Z real ad dc th @cmp @ev dr
  obtain ⟨a,ar,ai⟩ := onto i ik
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have hit := gh_pc_pin_real Z real ad dc th co dr (fun v z => Rd_entry_d v z D) (test co.1 co.2.1)
  have yes := gh_union_jump_correct Z real seq ff total dr er ne run ik ix
  let body p b := ∃ v, M.mem v R ∧ GhTagPair Z w R d v b p ∧ Rd_entry_d v d D
  have pc : GhPointclass Z w R θ (fun p => body p a) := by
    apply gh_pc_pin_real Z real ad dc th co ar body
    apply gh_pc_ex Z real ad dc th co (body:=fun t v => GhTagPair Z w R d v (r t) (l t) ∧ Rd_entry_d v d D)
    have tag := gh_pc_tag Z real ad dc th co spl (gh_pc_unconditional_top Z real ad dc th)
      co.2.1 (gh_real_comp Z real co.2.1 co.1) (gh_real_comp Z real co.1 co.1) d
    exact gh_pc_and Z real ad dc th tag (gh_pc_subst Z real ad dc th co.2.1 hit)
  apply gh_presented_of_pc Z real (fun p h => ((gh_jump_read Z seq ik ix p).mp h).1)
  apply gh_pc_congr Z pc
  intro p pf
  have pr := (real.2 _).mpr (fn0_function_l K pf)
  constructor
  · rintro ⟨v,vr,st,ok⟩
    exact ((yes _ vr _ dr _ ar _ pr st ai).mp ok).mpr rfl
  intro px
  obtain ⟨v,vr,st⟩ := gh_tag_pair Z real dr ar pr
  exact ⟨v,vr,st,(yes _ vr _ dr _ ar _ pr st ai).mpr (iff_of_true px rfl)⟩

include real idx ad dc th un in
set_option maxHeartbeats 3400000 in
theorem gh_union_wadge_below (height : GhUnionHeight (M:=M) U δ)
    (rw : RankedWadge (D:=M) w R Q α G) (hb : Rd_entry_d B ρ G) (rd' : M.mem ρ δ) :
    GhPresented Z w R θ B := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨pow,_,gn,_,compare⟩ := rw
  obtain ⟨bp,da⟩ := gn.bound_l hb
  obtain ⟨ru,ro⟩ := (height ρ).mp rd'
  obtain ⟨κ,ko,succ⟩ := KP.ordinal_successor_l K ro
  have dk := succ.predecessor_mem
  obtain ⟨F,Y,ff,fo,py,law⟩ := gh_union_successor_norm Z real idx ad dc th un ro succ ru
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {v} (h : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) κ F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,py,fun t tf => law t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtain ⟨P,resp,tot,test⟩ := gh_union_total_responses Z real ad dc th
  obtain ⟨d,e,_,_,tags⟩ := gh_tags Z real
  obtain ⟨H,seq⟩ := gh_jump_series Z w R F P d ko
  have inside i (ik : M.mem i κ) X (ix : Rd_entry_d i X H) : M.mem X Q :=
    (pow X).mpr fun p h => ((gh_jump_read Z seq ik ix p).mp h).1
  obtain ⟨X,dx⟩ := (seq.1.2.2 ρ).mp dk
  have xp := inside ρ dk X dx
  obtain ⟨r,ra,xr⟩ := gn.2.1 X xp
  have presented := gh_union_jump_presented Z real ad dc th seq ff tot tags.ar tags.br tags.ab fo @cmp @test dk dx
  have lt := gh_wadge_strict_of_not_reverse Z real finite (unary_wadge_semilinearity_of_ad Z real ad)
    ((pow X).mp xp) ((pow B).mp bp) (fun red => miss (gh_presented_down Z real ad dc th finite presented red))
  have rd := (compare X xp B bp r ra ρ da xr hb).mp lt
  obtainₛ D,bad := ⟪j ∈ κ | ∃ Y, rd_entry0_sat_l(j,Y,H) ∧ ∃ l ∈ j, rd_entry0_sat_l(Y,l,G)⟫
  obtain ⟨j,jd,mn⟩ := KP.mem_minimal_exists_d K ⟨ρ,(bad ρ).mpr ⟨dk,X,dx,r,rd,xr⟩⟩
  obtain ⟨jk,Y,jy,l,lj,yl⟩ := (bad j).mp jd
  have lk := ko.transitive j jk l lj
  obtain ⟨V,lv⟩ := (seq.1.2.2 l).mp lk
  have vp := inside l lk V lv
  obtain ⟨n,na,vn⟩ := gn.2.1 V vp
  have less := gh_jump_strict Z seq real ad finite ⟨e,tags.ar,tags.br,tags.ab⟩
    ff fo resp jk jy lj lv
  have nl := (compare V vp Y (inside j jk Y jy) n na l (gn.bound_l yl).2 vn yl).mp less
  exact mn l ((bad l).mpr ⟨lk,V,lv,n,nl,vn⟩) lj

#print axioms gh_union_jump_presented
#print axioms gh_union_wadge_below
end UltimateL.Intro.RankMarker
