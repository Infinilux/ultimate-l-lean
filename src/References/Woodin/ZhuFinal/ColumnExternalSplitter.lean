import ColumnSplitterLocalTrees
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M W : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem external_real_splits_ground_tests (AC : W.Models ZFC) (e : FullMap W M)
    {w R : W.Domain} {w' R' z : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w R)
    (real' : Baire_d J w' R') (zr : M.mem z R')
    (missing : ∀ y,W.mem y R → e.map y≠z) :
    ∃ F X PiMap U A,
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w w F ∧
      (∀ a,W.mem a X ↔ W.MemberSubset a F ∧ Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w a) ∧
      W.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) X w ∧ Maximal_d (ℳ:=W) X U ∧
      (∀ a,M.mem a A ↔ M.mem a (e.map X) ∧ PrefixTestHit (M:=M) z a) ∧
      (∀ y a,Rd_entry_d y a PiMap ↔ W.mem y R ∧ W.mem a X ∧ PrefixTestHit (M:=W) y a) ∧
      ∀ V,W.mem V U → ∃ x y,W.mem x V ∧ W.mem y V ∧ M.mem (e.map x) A ∧ ¬ M.mem (e.map y) A := by
  let T := ZFC.models_zf_l AC
  let L := kp_pair_l (ZF.modelsKP T)
  obtain ⟨F,X,PiMap,space,xset,ct,pr,indep⟩ := actual_prefix_tests T real
  obtain ⟨U,ult,finite⟩ := independent_family_ultrafilter AC real.1 indep
  let X0 := e.map X
  obtainₛ A,ar := ⟪a ∈ X0 | PrefixTestHit(z,a)⟫
  refine ⟨F,X,PiMap,U,A,space,xset,ct,ult,ar,pr,?_⟩
  intro V vu
  have VX := ult.1.1 V vu
  obtain ⟨E,ef,er⟩ := finite V vu
  have eR : W.MemberSubset E R := fun y ye=>((er y).mp ye).1
  obtain ⟨t,tF,tz,exclude⟩ := missing_real_excluded_prefix Z T e real.1 real real' space eR ef zr missing
  have hw0 := image_omega_kp_l e.map e.inj e.full T K real.1
  have ww := hw0.eq_l Z.1 real'.1
  have zfn : M.IsSetFunctionFromTo J z (e.map w) (e.map w) := ww.symm ▸ ((real'.2 z).mp zr)
  have em {s t : W.Domain} (st : W.MemberSubset s t) : M.MemberSubset (e.map s) (e.map t) := by
    intro p ps
    obtain ⟨q,qs,rfl⟩ := (e.full s p).mp ps
    exact e.mem.mpr (st q qs)
  have md {s t : W.Domain} (st : M.MemberSubset (e.map s) (e.map t)) : W.MemberSubset s t :=
    fun p ps=>e.mem.mp (st (e.map p) (e.mem.mpr ps))
  have cmp {s t : W.Domain} (sF : W.mem s F) (tF : W.mem t F)
      (sz : M.MemberSubset (e.map s) z) (tz : M.MemberSubset (e.map t) z) :
      PrefixComparable (M:=W) s t := by
    obtain ⟨n,nw,sf⟩ := (space s).mp sF
    obtain ⟨m,mw,tf⟩ := (space t).mp tF
    have is' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full sf
    have it' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full tf
    exact (ds_prefix_compare_l J Z.1 (hw0.isOrdinal K) (e.mem.mpr nw) (e.mem.mpr mw)
      is' it' zfn.1 sz tz).imp md md
  have noPos : ¬ (∀ d,W.mem d V → M.mem (e.map d) A) := by
    intro pos
    obtain ⟨S,tree,read⟩ := actual_local_positive_tree T real.1 space
      (fun d dx=>(xset d).mp dx) VX tF
    have branch : Branch_d (e.map F) (e.map S) z := by
      intro s sF sz
      obtain ⟨s0,sF0,rfl⟩ := (e.full F s).mp sF
      refine e.mem.mpr ((read s0).mpr ⟨sF0,cmp sF0 tF sz tz,?_⟩)
      intro d dv
      obtain ⟨_,u,ud,uz⟩ := (ar (e.map d)).mp (pos d dv)
      obtain ⟨u0,ud0,rfl⟩ := (e.full d u).mp ud
      exact ⟨u0,ud0,cmp sF0 ((xset d).mp (VX d dv) |>.1 u0 ud0) sz uz⟩
    obtain ⟨y,yf,yb⟩ := baire_tree_reflect Z T e real.1 space tree ⟨z,zfn,branch⟩
    have yr := (real.2 y).mpr yf
    obtain ⟨ty,yes⟩ := positive_tree_branch_tests T real.1 space (fun d dx=>(xset d).mp dx) VX tF yf yb read
    exact exclude y ((er y).mpr ⟨yr,.inl (fun d dv=>(pr y d).mpr ⟨yr,VX d dv,yes d dv⟩)⟩) ty
  have noNeg : ¬ (∀ d,W.mem d V → ¬ M.mem (e.map d) A) := by
    intro neg
    obtain ⟨S,tree,read⟩ := actual_local_negative_tree T real.1 space (a:=V) tF
    have branch : Branch_d (e.map F) (e.map S) z := by
      intro s sF sz
      obtain ⟨s0,sF0,rfl⟩ := (e.full F s).mp sF
      refine e.mem.mpr ((read s0).mpr ⟨sF0,cmp sF0 tF sz tz,?_⟩)
      intro d dv ⟨u,ud,us⟩
      exact neg d dv ((ar (e.map d)).mpr ⟨e.mem.mpr (VX d dv),e.map u,e.mem.mpr ud,fun x xu=>sz x (em us x xu)⟩)
    obtain ⟨y,yf,yb⟩ := baire_tree_reflect Z T e real.1 space tree ⟨z,zfn,branch⟩
    have yr := (real.2 y).mpr yf
    obtain ⟨ty,no⟩ := negative_tree_branch_tests T real.1 space (fun d dx=>(xset d).mp dx) VX tF yf yb read
    exact exclude y ((er y).mpr ⟨yr,.inr (fun d dv h=>no d dv ((pr y d).mp h).2.2)⟩) ty
  obtain ⟨x,xv,xa⟩ : ∃ x,W.mem x V ∧ M.mem (e.map x) A := Classical.byContradiction
    (fun no=>noNeg (fun x xv xa=>no ⟨x,xv,xa⟩))
  obtain ⟨y,yv,yna⟩ : ∃ y,W.mem y V ∧ ¬ M.mem (e.map y) A := Classical.byContradiction
    (fun no=>noPos (fun y yv=>Classical.byContradiction fun nya=>no ⟨y,yv,nya⟩))
  exact ⟨x,y,xv,yv,xa,yna⟩

#print axioms external_real_splits_ground_tests
end UltimateL.RouteCol
