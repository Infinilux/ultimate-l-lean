import UltimateL_WoodinGHConeRankRead
import YesMetaZFC.SetTheory.InnerModel.OrdinalPresentation

/-! Any one sufficiently long comparison reducible to the fixed real set
gives a code *inside* the full-real submodel returning an arbitrary lower
rank. Neither the original norm nor the chosen maps need be in that model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1200000 in
theorem gh_cone_rank_cut_code {w R I l h Q P B d d' Y F η o : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w I)
    (clock : GhDigits Z w l h) (prod : M.IsCartesianProduct J Q R R)
    (resp : GhResponses (M:=M) w R P) (dr : M.mem d R) (d'r : M.mem d' R) (ne : d ≠ d')
    (red : GhSignedReducible Z R I Y B)
    (cut : ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (M.mem p Y ↔ GhCutLess (M:=M) η F o x y)) :
    ∃ c s, M.mem c R ∧ M.mem s R ∧ ∀ x y, M.mem x R → M.mem y R →
      (GhConeRankEdge (M:=M) w R l h Q P B d c s x y ↔ GhCutLess (M:=M) η F o x y) := by
  obtain ⟨f,s,sr,cf,read⟩ : ∃ f s, M.mem s R ∧ Cont_d J I R f ∧
      ∀ p, M.mem p R → (M.mem p Y ↔ ∃ z, M.mem z R ∧ Rd_entry_d p z f ∧ (M.mem z B ↔ s=d)) := by
    rcases red with ⟨f,cf,pre⟩|⟨X,f,co,cf,pre⟩
    · refine ⟨f,d,dr,cf,fun p pr => (pre p).trans ((and_iff_right pr).trans ?_)⟩
      exact ⟨fun ⟨z,pz,zb⟩ => ⟨z,cf.1.output_mem_of_pairMember pz,pz,iff_of_true zb rfl⟩,
        fun ⟨z,_,pz,zb⟩ => ⟨z,pz,zb.mpr rfl⟩⟩
    · refine ⟨f,d',d'r,cf,fun p pr => (pre p).trans ((and_iff_right pr).trans ?_)⟩
      exact ⟨fun ⟨z,pz,zx⟩ => ⟨z,cf.1.output_mem_of_pairMember pz,pz,
        iff_of_false ((co _).mp zx).2 (Ne.symm ne)⟩,fun ⟨z,zr,pz,zb⟩ =>
        ⟨z,pz,(co z).mpr ⟨zr,fun zB => ne (zb.mp zB).symm⟩⟩⟩
  obtain ⟨c,cr,eval⟩ := resp f ((gh_continuous_iff_prefix_map Z real space).mp cf)
  refine ⟨c,s,cr,sr,fun x y xr yr => ?_⟩
  constructor
  · rintro ⟨p,pr,sp,z,zr,run,t⟩
    exact (cut p pr x xr y yr ((gh_fixed_split Z real clock pr xr yr).mp sp)).mp
      ((read p pr).mpr ⟨z,zr,(eval _ _ pr zr).mp ((gh_fixed_run Z prod cr pr).mp run),t.trans ⟨Z.1.eq_of_same_members s d,fun eq v => by rw [eq]⟩⟩)
  · intro lt
    obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr yr
    obtain ⟨z,zr,pz,t⟩ := (read p pr).mp ((cut p pr x xr y yr sp).mpr lt)
    exact ⟨p,pr,(gh_fixed_split Z real clock pr xr yr).mpr sp,z,zr,
      (gh_fixed_run Z prod cr pr).mpr ((eval _ _ pr zr).mpr pz),t.trans ⟨fun eq v => by rw [eq] ,Z.1.eq_of_same_members s d⟩⟩

variable {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)

include W Z in
private theorem rank_edge_image (w R l h Q P B d c s x y : L.Domain) :
    GhConeRankEdge (M:=L) w R l h Q P B d c s x y ↔
      GhConeRankEdge (M:=M) (e.map w) (e.map R) (e.map l) (e.map h) (e.map Q)
        (e.map P) (e.map B) (e.map d) (e.map c) (e.map s) (e.map x) (e.map y) := by
  let ρ : Env L 12 := ⟨fun i => [w,R,l,h,Q,P,B,d,c,s,x,y].get i,fun _ => w⟩
  have eq := delta0_image_l e.map e.inj e.full (ghConeRankEdge_delta
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)) ρ
  simp only [ghConeRankEdge_sat_l W.1,ghConeRankEdge_sat_l Z.1] at eq
  exact eq

set_option maxHeartbeats 1800000 in
theorem gh_cone_rank_hit {w R l h Q P B d c s i : L.Domain} {η F o : M.Domain}
    (rr : Baire_d (kp_pair_l (ZF.modelsKP W)) w R)
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F (e.map R) η)
    (onto : M.IsSetSurjectiveOnto J F (e.map R) η) (oi : M.mem o η) (lt : M.mem (e.map i) o)
    (cr : L.mem c R) (sr : L.mem s R)
    (cmp : ∀ x y, M.mem x (e.map R) → M.mem y (e.map R) →
      (GhConeRankEdge (M:=M) (e.map w) (e.map R) (e.map l) (e.map h) (e.map Q)
        (e.map P) (e.map B) (e.map d) (e.map c) (e.map s) x y ↔ GhCutLess (M:=M) η F o x y)) :
    ∃ p, L.mem p R ∧ GhConeRankRead W w R l h Q P B d p i := by
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  obtainₛ C,rel,rC := ⟪x,y ∈ R | GhConeRankEdge(w,R,l,h,Q,P,B,d,c,s,x,y)⟫ using I
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have test x y (xr : M.mem x (e.map R)) (yr : M.mem y (e.map R)) :
      Rd_entry_d x y (e.map C) ↔ GhCutLess (M:=M) η F o x y := by
    obtain ⟨u,ur,rfl⟩ := (e.full R _).mp xr
    obtain ⟨v,vr,rfl⟩ := (e.full R _).mp yr
    exact (edge u v C).symm.trans ((rC u v).trans ((and_iff_right ur).trans
      ((and_iff_right vr).trans ((rank_edge_image Z W e w R l h Q P B d c s u v).trans
        (cmp _ _ xr yr)))))
  obtain ⟨u₀,ur₀,uo⟩ := onto o oi
  obtain ⟨u,ur,rfl⟩ := (e.full R _).mp ur₀
  obtainₛ D,rD := ⟪x ∈ R | rd_entry0_sat_l(x,u,C)⟫ via₀ k
  have ds x : M.mem x (e.map D) ↔ M.mem x (e.map R) ∧ Rd_entry_d x (e.map u) (e.map C) := by
    constructor
    · intro xd
      obtain ⟨a,ad,rfl⟩ := (e.full D _).mp xd
      obtain ⟨ar,au⟩ := (rD a).mp ad
      exact ⟨e.mem.mpr ar,(edge a u C).mp au⟩
    · rintro ⟨xr,xu⟩
      obtain ⟨a,ar,rfl⟩ := (e.full R _).mp xr
      exact e.mem.mpr ((rD a).mpr ⟨ar,(edge a u C).mpr xu⟩)
  obtain ⟨H,collapse,vals⟩ := gh_initial_cut_collapse_exact Z ord fn onto oi uo test ds
  obtain ⟨A,G,native⟩ := wc_map_exists_l W (image_wf_reflect_l e.map e.full (collapse.well_founded_l K))
  obtain rfl : H = e.map G := Wc_map_d.graph_unique_l Z collapse (wc_image_l W.1 Z.1 e.map e.inj e.full native)
  obtain ⟨v₀,vr₀,vi⟩ := onto _ (ord.transitive _ oi _ lt)
  obtain ⟨v,vr,rfl⟩ := (e.full R _).mp vr₀
  obtain ⟨a,ar,sa⟩ := gh_split_pair W rr cr sr
  obtain ⟨b,br,sb⟩ := gh_split_pair W rr ur vr
  obtain ⟨p,pr,sp⟩ := gh_split_pair W rr ar br
  exact ⟨p,pr,a,b,c,s,u,v,C,D,A,G,sp,sa,sb,rel.1,rC,rD,native,
    (edge v i G).mpr ((vals _ _).mpr ⟨vr₀,lt,vi⟩)⟩

#print axioms gh_cone_rank_cut_code
#print axioms gh_cone_rank_hit
end UltimateL.Intro.RankMarker
