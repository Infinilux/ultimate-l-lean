import UBBooleanFieldsDown
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem small_cell_image (e : FullMap N M) {A B C D h x i : N.Domain}
    (wf : Wf_rel_d (e.map A) (e.map B)) :
    SmallCell W A B C D h x i ↔ SmallCell Z (e.map A) (e.map B) (e.map C) (e.map D) (e.map h) (e.map x) (e.map i) := by
  constructor
  · rintro ⟨V,sv,q,iq,qv,first⟩
    refine ⟨e.map V,bool_sem_image Z W e sv,e.map q,(bool_entry_image Z W e).mp iq,e.mem.mpr qv,?_⟩
    intro j ji t jt tv
    obtain ⟨j',j'i,rfl⟩ := (e.full i j).mp ji
    obtain ⟨j'',t',jt',eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full jt
    have ej := e.inj eq
    subst j''
    exact first j' j'i t' jt' (e.mem.mp tv)
  · rintro ⟨V,sv,q,iq,qv,first⟩
    obtain ⟨V',sv',uniq⟩ := bsem_exists_unique_l J W (bool_wf_down Z W e wf) C D x
    obtain ⟨U,su,unique⟩ := bsem_exists_unique_l I Z wf (e.map C) (e.map D) (e.map x)
    obtain rfl : V=e.map V' := (unique V sv).trans (unique _ (bool_sem_image Z W e sv')).symm
    obtain ⟨i',q',iq',eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full iq
    obtain rfl := e.inj eq
    exact ⟨V',sv',q',iq',e.mem.mp qv,fun j ji t jt tv=>
      first (e.map j) (e.mem.mpr ji) (e.map t) ((bool_entry_image Z W e).mp jt) (e.mem.mpr tv)⟩

include Z W in
theorem small_rank_image (e : FullMap N M) {A B C D h x i δ z : N.Domain}
    (wf : Wf_rel_d (e.map A) (e.map B)) :
    SmallRank W A B C D h δ z x i ↔
      SmallRank Z (e.map A) (e.map B) (e.map C) (e.map D) (e.map h) (e.map δ) (e.map z) (e.map x) (e.map i) := by
  refine or_congr (and_congr e.mem.symm (small_cell_image Z W e wf)) (and_congr ⟨congrArg e.map,fun h=>e.inj h⟩ (not_congr ?_))
  constructor
  · rintro ⟨j,jδ,c⟩
    exact ⟨e.map j,e.mem.mpr jδ,(small_cell_image Z W e wf).mp c⟩
  · rintro ⟨j,jδ,c⟩
    obtain ⟨j',j'δ,rfl⟩ := (e.full δ j).mp jδ
    exact ⟨j',j'δ,(small_cell_image Z W e wf).mpr c⟩

include Z W in
theorem response_image (e : FullMap N M) {C x i a : N.Domain} :
    ReadResponse C x i a ↔ ReadResponse (e.map C) (e.map x) (e.map i) (e.map a) := by
  constructor
  · rintro ⟨s,j,ji,sj,sx⟩
    exact ⟨e.map s,e.map j,image_kpair_l e.map e.full ji,(bool_entry_image Z W e).mp sj,
      (image_subset_iff_l e.map e.inj e.full).mpr sx⟩
  · rintro ⟨s,j,ji,sj,sx⟩
    obtain ⟨s',j',sj',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full sj
    exact ⟨s',j',(image_kpair_iff_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mpr ji,sj',
      (image_subset_iff_l e.map e.inj e.full).mp sx⟩

include Z W in
/-- A smaller model which has the response code and the input real
recovers the literal output real, even when its other reals differ. -/
theorem response_output_down (e : FullMap N M) {C x w : N.Domain} {y : M.Domain}
    (yf : Fn0_d (e.map w) (e.map w) y)
    (read : ∀ i a, Rd_entry_d i a y ↔ ReadResponse (e.map C) (e.map x) i a) :
    ∃ y', Fn0_d w w y' ∧ e.map y'=y := by
  obtainₛ (point) y',ff,rr := ⟪i ∈ w ↦ a ∈ w | ReadResponse(C,x,i,a)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := yf.2.1 (e.map i) (e.mem.mpr iw)
    obtain ⟨a',a'w,rfl⟩ := (e.full w a).mp aw
    refine ⟨a',a'w,(response_image Z W e).mpr ((read ..).mp ia),fun b h=>?_⟩
    exact e.inj ((fn0_function_l K yf).1.2 (e.map i) (e.map a') (e.map b) ia ((read ..).mpr ((response_image Z W e).mp h)))
  have img := KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full ff
  have eq : e.map y'=y := (fn0_of_function_l K img).ext_l Z.1 yf (fun i iw=>by
    obtain ⟨i',i'w,rfl⟩ := (e.full w i).mp iw
    obtain ⟨a,aw,ia⟩ := ff.2.2 i' i'w
    exact ⟨e.map a,(bool_entry_image Z W e).mp ia,(read ..).mpr ((response_image Z W e).mp ((rr i' a).mp ia).2)⟩)
  exact ⟨y',fn0_of_function_l (ZF.modelsKP W) ff,eq⟩

#print axioms small_rank_image
#print axioms response_output_down
end UltimateL.HODSeat.UBScaleSource
