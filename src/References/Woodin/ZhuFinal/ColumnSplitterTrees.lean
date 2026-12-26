import ColumnIndependentTests
import ColumnDegreeBranch
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M W : Structure.{0}} (Z : M.Models ZF) (T : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "L" => kp_pair_l (ZF.modelsKP T)

include Z T in
theorem image_finite_actual (e : FullMap W M) {w F : W.Domain} (_hw : W.IsOmega w)
    (finite : Finite_d L w F) : Finite_d J (e.map w) (e.map F) := by
  obtain ⟨n,nw,g,gj⟩ := finite
  exact ⟨e.map n,e.mem.mpr nw,e.map g,image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gj⟩

include Z T in
theorem missing_real_excluded_prefix (e : FullMap W M) {w R F E : W.Domain} {w' R' z : M.Domain}
    (hw : W.IsOmega w) (real : Baire_d L w R) (real' : Baire_d J w' R')
    (space : Fseq_space_d L w w F) (sub : W.MemberSubset E R)
    (finite : Finite_d L w E) (zr : M.mem z R')
    (missing : ∀ y,W.mem y R → e.map y≠z) :
    ∃ t,W.mem t F ∧ M.MemberSubset (e.map t) z ∧
      ∀ y,W.mem y E → ¬ W.MemberSubset t y := by
  have hw0 := image_omega_kp_l e.map e.inj e.full T K hw
  have ww := hw0.eq_l Z.1 real'.1
  obtain ⟨P,pr⟩ := KP.exists_singleton K z
  obtain ⟨o,oe,ow⟩ := real'.1.1.1
  have pf := ZF.finite_insert_l J Z real'.1 (ZF.finite_empty_l J Z real'.1 oe)
    (fun x=>(pr x).trans ⟨Or.inr,fun h=>h.elim (fun xh=>(oe x xh).elim) id⟩)
  have nf := image_finite_actual Z T e hw finite
  have en : M.MemberSubset (e.map E) R' := by
    intro x xe
    obtain ⟨y,yE,rfl⟩ := (e.full E x).mp xe
    have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full
      ((real.2 y).mp (sub y yE))
    exact (real'.2 (e.map y)).mpr (ww ▸ fn)
  have disj y (yp : M.mem y P) : ¬ M.mem y (e.map E) := by
    have eq := (pr y).mp yp
    subst y
    intro ze
    obtain ⟨v,vE,ev⟩ := (e.full E z).mp ze
    exact missing v (sub v vE) ev
  obtain ⟨n,nw,bound⟩ := finite_real_separation_bound Z real'
    (fun y yp=>((pr y).mp yp).symm ▸ zr) en pf (ww ▸ nf) disj
  obtain ⟨t,tf,tr,_⟩ := ds_prefix_l J Z real'.1 ((real'.2 z).mp zr) nw
  have fs := image_fseq_l T Z e.map e.inj e.full hw hw0 space
  obtain ⟨t0,tF,rfl⟩ := (e.full F t).mp ((fs t).mpr ⟨n,ww.symm ▸ nw,ww.symm ▸ tf⟩)
  refine ⟨t0,tF,(ds_restrict_iff_l J tf ((real'.2 z).mp zr).1).mp tr,?_⟩
  intro y ye ty
  obtain ⟨k,kn,a,b,ka,kb,ne⟩ := bound z (e.map y) ((pr z).mpr rfl) (e.mem.mpr ye)
  have tfy : M.IsSetFunctionFromTo J (e.map y) w' w' :=
    (real'.2 (e.map y)).mp (en (e.map y) (e.mem.mpr ye))
  obtain ⟨c,cw,kc⟩ := tf.2.2 k kn
  obtain ⟨p,pp,pt⟩ := kc
  obtain ⟨q,qt,rfl⟩ := (e.full t0 p).mp pt
  have kb' : Rd_entry_d k c (e.map y) := ⟨e.map q,pp,e.mem.mpr (ty q qt)⟩
  have ka' : Rd_entry_d k c z := (tr.2 k c).mp ⟨e.map q,pp,pt⟩ |>.2
  exact ne (((real'.2 z).mp zr).1.2 k a c ka ka' |>.trans (tfy.1.2 k b c kb kb').symm)

include Z T in
theorem baire_tree_reflect (e : FullMap W M) {w F S : W.Domain}
    (hw : W.IsOmega w) (space : Fseq_space_d L w w F)
    (tree : Tree_d F S)
    (path : ∃ z,M.IsSetFunctionFromTo J z (e.map w) (e.map w) ∧ Branch_d (e.map F) (e.map S) z) :
    ∃ z,W.IsSetFunctionFromTo L z w w ∧ Branch_d F S z := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,inj⟩ := ZF.countable_fseq_l L T hw (ZF.exists_inclusionInjection T L (fun _ h=>h)) space
  obtain ⟨a,r,rank,_⟩ := gh_wellordered_tree_rank T hw (hw.isOrdinal (ZF.modelsKP T)) inj space tree
    (fun z zf zt=>no ⟨z,zf,zt⟩)
  have hw' := image_omega_kp_l e.map e.inj e.full T K hw
  have fs' := image_fseq_l T Z e.map e.inj e.full hw hw' space
  have treeImage : Mh_tree_d (M:=W) w w S ↔ Mh_tree_d (M:=M) (e.map w) (e.map w) (e.map S) := by
    let ρ : Env W 3 := ⟨fun i=>[w,w,S].get i,fun _=>w⟩
    exact (mh_tree_sat_l T.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e.map e.inj e.full (mh_tree_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
      (mh_tree_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))
  have rankImage : Cg_rank_d (M:=W) w w S a r ↔ Cg_rank_d (M:=M) (e.map w) (e.map w) (e.map S) (e.map a) (e.map r) := by
    let ρ : Env W 5 := ⟨fun i=>[w,w,S,a,r].get i,fun _=>w⟩
    exact (cg_rank0_sat_l (ZF.modelsKP T) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
      ((delta0_image_l e.map e.inj e.full (cg_rank0_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
      (cg_rank0_sat_l K (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  obtain ⟨z,zf,zt⟩ := path
  exact Cg_rank_d.no_branch_l Z hw' fs' ((mh_tree_iff_l Z hw' fs').mp (treeImage.mp ((mh_tree_iff_l T hw space).mpr tree))) (rankImage.mp rank) zf zt

#print axioms missing_real_excluded_prefix
#print axioms baire_tree_reflect
end UltimateL.RouteCol
