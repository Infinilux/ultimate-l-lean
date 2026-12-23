import UltimateL_WoodinGHJumpSeries
import UltimateL_WoodinGHRealCollection
import UltimateL_WoodinGHMinimumDown

/-! A Wadge ranking has length Theta. Semilinearity suffices for the lower bound, so the comparison can be used in same-real inner models without importing DC. -/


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

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (rw : RankedWadge (D:=M) w R Q α G)
variable (semi : UnaryWadgeSemilinearity (D:=M) w R)

set_predicate GhUnionRow / ghUnionRow_m (R P B c A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ R ∧ ∃ y ∈ R, GhRun(P,c,x,y) ∧ y ∈ B⟫

set_predicate GhUnionTruncate / ghUnionTruncate_m (θ d i k) in M using Z.1 :=
  ⟪(i ∈ θ ∧ GhEqual(k,i)) ∨ (i ∉ θ ∧ GhEqual(k,d))⟫

include real th rw in
set_option maxHeartbeats 3000000 in
theorem gh_union_ranked_bound : ¬ M.mem θ α := by
  intro ta
  obtain ⟨pow,oa,gn,onto,cmp⟩ := rw
  obtain ⟨B,bq,hb⟩ := onto θ ta
  obtain ⟨P,resp⟩ := gh_responses Z real
  obtain ⟨d,dt⟩ := th.2.1.1
  obtainₛ (point) F,ff,read := ⟪c ∈ R ↦ k ∈ θ | ∃ A, GhUnionRow(R,P,B,c,A) ∧
    ∃ i, rd_entry0_sat_l(A,i,G) ∧ GhUnionTruncate(θ,d,i,k)⟫ using J
  case value =>
    intro c _
    obtainₛ A,ca := ⟪x ∈ R | ∃ y ∈ R, GhRun(P,c,x,y) ∧ y ∈ B⟫
    have aq := (pow A).mpr fun _ h => ((ca _).mp h).1
    obtain ⟨i,_,ai⟩ := gn.2.1 A aq
    obtain ⟨k,kt,ik⟩ : ∃ k, M.mem k θ ∧ GhUnionTruncate (M:=M) θ d i k := by
      by_cases it : M.mem i θ
      · exact ⟨i,it,.inl ⟨it,rfl⟩⟩
      exact ⟨d,dt,.inr ⟨it,rfl⟩⟩
    refine ⟨k,kt,⟨A,ca,i,ai,ik⟩,?_⟩
    rintro j ⟨C,cc,l,cl,lj⟩
    obtain rfl := Z.1.eq_of_same_members A C fun x => (ca x).trans (cc x).symm
    obtain rfl := (fn0_function_l K gn).1.2 _ _ _ ai cl
    rcases ik with ⟨h,e⟩|⟨h,e⟩
    · exact e.trans (lj.resolve_right (fun t => t.1 h)).2.symm
    exact e.trans (lj.resolve_left (fun t => h t.1)).2.symm
  refine th.2.1.2 ⟨F,ff,?_⟩
  intro i it
  have ia := oa.transitive θ ta i it
  obtain ⟨A,aq,ai⟩ := onto i ia
  obtain ⟨h,m,law⟩ := ((cmp A aq B bq i ia θ ta ai hb).mpr it).1
  obtain ⟨c,cr,read'⟩ := resp h m
  refine ⟨c,cr,(read _ _).mpr ⟨cr,A,?_,i,ai,.inl ⟨it,rfl⟩⟩⟩
  intro x
  constructor
  · intro xa
    have xr := (pow A).mp aq _ xa
    obtain ⟨y,yr,xy⟩ := (fn0_function_l K m.1).2.2 x xr
    exact ⟨xr,y,yr,(read' x y xr yr).mpr xy,(law x xr y yr xy).mp xa⟩
  rintro ⟨xr,y,yr,run,yb⟩
  exact (law x xr y yr ((read' x y xr yr).mp run)).mpr yb

include real th rw semi in
set_option maxHeartbeats 3000000 in
theorem gh_union_ranked_theta : α = θ := by
  apply Classical.byContradiction
  intro ne
  have at' := ((KP.ordinal_trichotomy_l K rw.2.1 th.1).resolve_left ne).resolve_right
    (gh_union_ranked_bound Z real th rw)
  obtain ⟨pow,oa,gn,_,cmp⟩ := rw
  obtain ⟨κ,kt,ak⟩ := (gh_theta_limit Z real th).2.2 α at'
  have ko := th.1.mem kt
  obtain ⟨F,ff,onto⟩ : ∃ F, M.IsSetFunctionFromTo J F R κ ∧ M.IsSetSurjectiveOnto J F R κ :=
    Classical.byContradiction fun no => th.2.2 κ kt ⟨⟨α,ak⟩,no⟩
  obtain ⟨P,resp⟩ := gh_responses Z real
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨d,e,_,_,tags⟩ := gh_tags Z real
  obtain ⟨H,seq⟩ := gh_jump_series Z w R F P d ko
  have inside i (ik : M.mem i κ) X (ix : Rd_entry_d i X H) : M.mem X Q :=
    (pow X).mpr fun p h => ((gh_jump_read Z seq ik ix p).mp h).1
  obtain ⟨X,ax⟩ := (seq.1.2.2 α).mp ak
  obtain ⟨r,ra,xr⟩ := gn.2.1 X (inside α ak X ax)
  obtainₛ D,bad := ⟪j ∈ κ | ∃ Y, rd_entry0_sat_l(j,Y,H) ∧ ∃ l ∈ j, rd_entry0_sat_l(Y,l,G)⟫
  obtain ⟨j,jd,mn⟩ := KP.mem_minimal_exists_d K ⟨α,(bad α).mpr ⟨ak,X,ax,r,ra,xr⟩⟩
  obtain ⟨jk,Y,jy,l,lj,yl⟩ := (bad j).mp jd
  have lk := ko.transitive j jk l lj
  obtain ⟨V,lv⟩ := (seq.1.2.2 l).mp lk
  have vp := inside l lk V lv
  obtain ⟨n,na,vn⟩ := gn.2.1 V vp
  have less := gh_jump_strict_of_semilinear Z seq real semi finite ⟨e,tags.ar,tags.br,tags.ab⟩
    ff onto resp jk jy lj lv
  have nl := (cmp V vp Y (inside j jk Y jy) n na l (gn.bound_l yl).2 vn yl).mp less
  exact mn l ((bad l).mpr ⟨lk,V,lv,n,nl,vn⟩) lj

#print axioms gh_union_ranked_bound
#print axioms gh_union_ranked_theta
end UltimateL.Intro.RankMarker
