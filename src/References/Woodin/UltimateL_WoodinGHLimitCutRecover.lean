import UltimateL_WoodinGHShortCutFamily

/-! For limit κ a strict cutoff comparison identifies its own support as
the reals having an outgoing edge. The support rank collapses onto κ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLimitCompare / ghLimitCompare_m (κ η F x y) in M :=
  ⟪∃ j ∈ κ, rd_entry0_sat_l(x,j,F) ∧ ∃ h ∈ η, rd_entry0_sat_l(y,h,F) ∧ j ∈ h⟫

include Z in
theorem gh_limit_cut_of_earlier {κ η F x y : M.Domain} (ord : M.IsOrdinal η) (ok : M.IsOrdinal κ)
    (below : M.MemberSubset κ η) :
    (∃ i, M.mem i κ ∧ GhCutLess (M:=M) η F i x y) ↔ GhLimitCompare (M:=M) κ η F x y := by
  constructor
  · rintro ⟨i,ik,j,ji,xj,h,hi,yh,jh,notij⟩
    have jk : M.mem j κ := by
      rcases KP.ordinal_trichotomy_l K (ord.mem ji) (ok.mem ik) with eq|lt|gt
      · exact eq.symm ▸ ik
      · exact ok.transitive _ ik _ lt
      · exact (notij gt).elim
    exact ⟨j,jk,xj,h,hi,yh,jh⟩
  · rintro ⟨j,jk,xj,h,hi,yh,jh⟩
    exact ⟨j,jk,j,below _ jk,xj,h,hi,yh,jh,KP.mem_irrefl_d K j⟩

set_option maxHeartbeats 1300000 in
theorem gh_tagged_limit_rank_collapse {κ η R F C D : M.Domain}
    (lim : M.IsLimitOrdinal κ) (sub : M.MemberSubset κ η)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhLimitCompare (M:=M) κ η F x y))
    (ds : ∀ x, M.mem x D ↔ M.mem x R ∧ ∃ y, M.mem y R ∧ Rd_entry_d x y C) :
    ∃ H, Wc_map_d D C κ H ∧ ∀ x j, Rd_entry_d x j H ↔ M.mem x R ∧ M.mem j κ ∧ Rd_entry_d x j F := by
  have dom x (xr : M.mem x R) j (xj : Rd_entry_d x j F) : M.mem x D ↔ M.mem j κ := by
    constructor
    · intro xd
      obtain ⟨_,y,yr,xy⟩ := (ds x).mp xd
      obtain ⟨j',jk,xj',_⟩ := (cmp _ _ xr yr).mp xy
      exact fn.1.2 _ j' j xj' xj ▸ jk
    · intro jk
      obtain ⟨v,vk,jv⟩ := lim.2.2 _ jk
      obtain ⟨y,yr,yv⟩ := onto _ (sub _ vk)
      exact (ds _).mpr ⟨xr,y,yr,(cmp _ _ xr yr).mpr ⟨j,jk,xj,v,sub _ vk,yv,jv⟩⟩
  obtainₛ (point) H,hf,read := ⟪x ∈ D ↦ j ∈ κ | rd_entry0_sat_l(x,j,F)⟫ using J
  case value =>
    intro x xd
    have xr := ((ds _).mp xd).1
    obtain ⟨j,_,xj⟩ := fn.2.2 _ xr
    exact ⟨j,(dom _ xr _ xj).mp xd,xj,fun u xu => fn.1.2 _ _ _ xj xu⟩
  have exactRead x j : Rd_entry_d x j H ↔ M.mem x R ∧ M.mem j κ ∧ Rd_entry_d x j F := by
    refine (read x j).trans ⟨fun h => ⟨((ds _).mp h.1).1,(dom _ ((ds _).mp h.1).1 _ h.2).mp h.1,h.2⟩,?_⟩
    exact fun h => ⟨(dom _ h.1 _ h.2.2).mpr h.2.1,h.2.2⟩
  have hit j (jk : M.mem j κ) : ∃ x, M.mem x D ∧ Rd_entry_d x j H := by
    obtain ⟨x,xr,xj⟩ := onto _ (sub _ jk)
    exact ⟨x,(dom _ xr _ xj).mpr jk,(exactRead x j).mpr ⟨xr,jk,xj⟩⟩
  refine ⟨H,⟨lim.1.transitive,fn0_of_function_l K hf,hit,?_⟩,exactRead⟩
  intro x xd i ik xi j jk
  have src := ((exactRead x i).mp xi).2.2
  constructor
  · intro ji
    obtain ⟨b,bd,bj⟩ := hit j jk
    exact ⟨b,bd,(cmp _ _ ((ds _).mp bd).1 ((ds _).mp xd).1).mpr
      ⟨j,jk,((exactRead b j).mp bj).2.2,i,sub _ ik,src,ji⟩,bj⟩
  · rintro ⟨b,bd,bx,bj⟩
    obtain ⟨m,_,bm,n,_,xn,mn⟩ := (cmp _ _ ((ds _).mp bd).1 ((ds _).mp xd).1).mp bx
    exact fn.1.2 _ _ _ bm ((exactRead b j).mp bj).2.2 ▸ fn.1.2 _ _ _ xn src ▸ mn

set_option maxHeartbeats 1300000 in
theorem gh_named_limit_compare_surjects {κ η w R F C B S : M.Domain}
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal κ) (sub : M.MemberSubset κ η)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (t : Seed (M:=M) B R S) (named : La_d S C) (cr : M.MemberSubset C R)
    (test : ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (M.mem p C ↔ GhLimitCompare (M:=M) κ η F x y)) :
    ∃ G, La_d S G ∧ M.IsSetFunctionFromTo J G R κ ∧ M.IsSetSurjectiveOnto J G R κ := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  let b : L.Domain := ⟨C,named⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K rv.1).eq_l Z.1 real.1).symm
  obtain ⟨V,edge⟩ := gh_lift_tagged_relation Z k e (w:=v) (R:=r) (Y:=b) real cr
  have cmp x y (xr : M.mem x R) (yr : M.mem y R) : Rd_entry_d x y (e.map V) ↔ GhLimitCompare (M:=M) κ η F x y := by
    constructor
    · intro xy
      obtain ⟨_,_,p,pc,sp⟩ := (edge x y).mp xy
      exact (test p (cr _ pc) x xr y yr sp).mp pc
    · intro xy
      obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr yr
      exact (edge x y).mpr ⟨xr,yr,p,(test _ pr _ xr _ yr sp).mpr xy,sp⟩
  obtainₛ D,rd := ⟪x ∈ r | ∃ y ∈ r, rd_entry0_sat_l(x,y,V)⟫ via₀ k
  have ed := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have ds x : M.mem x (e.map D) ↔ M.mem x R ∧ ∃ y, M.mem y R ∧ Rd_entry_d x y (e.map V) := by
    constructor
    · intro xd
      obtain ⟨u,ud,rfl⟩ := (e.full D _).mp xd
      obtain ⟨ur,y,yr,uy⟩ := (rd _).mp ud
      exact ⟨e.mem.mpr ur,e.map y,e.mem.mpr yr,(ed _ _ _).mp uy⟩
    · rintro ⟨xr,y,yr,xy⟩
      obtain ⟨u,ur,rfl⟩ := (e.full r _).mp xr
      obtain ⟨v,vr,rfl⟩ := (e.full r _).mp yr
      exact e.mem.mpr ((rd _).mpr ⟨ur,v,vr,(ed _ _ _).mpr xy⟩)
  obtain ⟨_,collapse,_⟩ := gh_tagged_limit_rank_collapse Z lim sub fn onto cmp ds
  obtain ⟨A,f,native⟩ := wc_map_exists_l W (image_wf_reflect_l e.map e.full (collapse.well_founded_l K))
  have eq := Wc_map_d.unique_l Z (wc_image_l W.1 Z.1 e.map e.inj e.full native) collapse
  obtain ⟨i,ik⟩ := lim.2.1
  obtain ⟨j,ja,_⟩ := (e.full A i).mp (eq.symm ▸ ik)
  obtain ⟨G,gg,hit⟩ := gh_totalize_subset_surjection W (fun u ud => ((rd u).mp ud).1) ⟨j,ja⟩
    (fn0_function_l k native.function) native.onto
  refine ⟨e.map G,G.property,eq ▸ image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gg,?_⟩
  intro i io
  obtain ⟨j,ja,rfl⟩ := (e.full A i).mp (eq.symm ▸ io)
  obtain ⟨x,xr,xj⟩ := hit j ja
  exact ⟨e.map x,e.mem.mpr xr,(ed _ _ _).mp xj⟩

#print axioms gh_named_limit_compare_surjects
end UltimateL.Intro.RankMarker
