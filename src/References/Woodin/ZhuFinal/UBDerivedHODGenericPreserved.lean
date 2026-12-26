import UBDerivedHODGenericRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 2000000

include Z ZE in
theorem vp_filter_image (e : FullMap M E) {a l z H : M.Domain}
    (filter : VpFilter a l z H) :
    VpFilter (M:=E) (e.map a) (e.map l) (e.map z) (e.map H) := by
  have ent i j := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 i j l
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr filter.1,
    fun h=>filter.2.1 (e.mem.mp h),?_,?_,?_⟩
  · obtain ⟨p,h⟩ := filter.2.2.1
    exact ⟨e.map p,e.mem.mpr h⟩
  · intro p ph q qa pq
    obtain ⟨i,ih,rfl⟩ := (e.full H p).mp ph
    obtain ⟨j,ja,rfl⟩ := (e.full a q).mp qa
    exact e.mem.mpr (filter.2.2.2.1 i ih j ja ((ent i j).mpr pq))
  · intro p ph q qh
    obtain ⟨i,ih,rfl⟩ := (e.full H p).mp ph
    obtain ⟨j,jh,rfl⟩ := (e.full H q).mp qh
    obtain ⟨r,rh,ri,rj⟩ := filter.2.2.2.2 i ih j jh
    exact ⟨e.map r,e.mem.mpr rh,(ent r i).mp ri,(ent r j).mp rj⟩

include Z ZE in
theorem vp_global_dense_pull (e : FullMap M E) {a l z D : M.Domain}
    (dense : Dense_set_d E (e.map a) (e.map l) (e.map z) (e.map D)) :
    Dense_set_d M a l z D := by
  have ent i j := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 i j l
  refine ⟨fun p pd=>⟨e.mem.mp (dense.1 _ (e.mem.mpr pd)).1,
    fun eq=>(dense.1 _ (e.mem.mpr pd)).2 (congrArg e.map eq)⟩,?_⟩
  intro p pa pz
  obtain ⟨q,qq,qd⟩ := dense.2 (e.map p) (e.mem.mpr pa) (fun eq=>pz (e.inj eq))
  obtain ⟨r,ra,rfl⟩ := (e.full a q).mp qq.1
  exact ⟨r,⟨ra,fun eq=>qq.2.1 (congrArg e.map eq),(ent r p).mpr qq.2.2⟩,e.mem.mp qd⟩

include Z ZE in
/-- Every old point generic on a preserved bounded ordinal index is
generic over the final actual HOD, even when that HOD has other new
sets. The only preservation requested is for subsets of this poset,
not for arbitrary truth or new ordinal definitions. -/
theorem vp_hod_generic_preserved (e : FullMap M E) {S : M.Domain}
    {T : E.Domain} {a l z : (hb_model_l Z S).Domain} {H : M.Domain}
    (order : Cond_order_d (hb_model_l Z S) a l z)
    (gen : Generic_d (hb_model_l Z S) a l z (fun q=>M.mem q.val H))
    (sub : M.MemberSubset H a.val)
    (ha : Hb_d T (e.map a.val)) (hl : Hb_d T (e.map l.val)) (hz : Hb_d T (e.map z.val))
    (preserve : ∀ D,E.MemberSubset D (e.map a.val)→Hb_d T D→
      ∃ D₀,Hb_d S D₀∧e.map D₀=D) :
    let a' : (hb_model_l ZE T).Domain := ⟨e.map a.val,ha⟩
    let l' : (hb_model_l ZE T).Domain := ⟨e.map l.val,hl⟩
    let z' : (hb_model_l ZE T).Domain := ⟨e.map z.val,hz⟩
    Cond_order_d (hb_model_l ZE T) a' l' z' ∧
      Generic_d (hb_model_l ZE T) a' l' z' (fun q=>E.mem q.val (e.map H)) := by
  intro a' l' z'
  have ord := (hod_order_read Z S).mp order
  have oe := image_cond_order_l K ZE.1 e.map e.inj e.full ord
  have ord' : Cond_order_d (hb_model_l ZE T) a' l' z' :=
    (hod_order_read ZE T).mpr oe
  have g := (hod_generic_read Z S order).mp ⟨gen,sub⟩
  refine ⟨ord',((hod_generic_read ZE T ord').mpr ⟨vp_filter_image Z ZE e g.1,?_⟩).1⟩
  intro D hd dd
  have ds : E.MemberSubset D (e.map a.val) := fun p pd=>(dd.1 p pd).1
  obtain ⟨D₀,d₀,rfl⟩ := preserve D ds hd
  obtain ⟨q,qh,qd⟩ := g.2 D₀ d₀ (vp_global_dense_pull Z ZE e dd)
  exact ⟨e.map q,e.mem.mpr qh,e.mem.mpr qd⟩

#print axioms vp_filter_image
#print axioms vp_global_dense_pull
#print axioms vp_hod_generic_preserved
end UltimateL.HODSeat.RelativeDegree.Vopenka
