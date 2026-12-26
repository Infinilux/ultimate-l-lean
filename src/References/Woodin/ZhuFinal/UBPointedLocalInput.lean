import UBPointedFrameSplit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 2000000

/-- A local model containing z and the canonical clock reproduces any
ambient finite input prefix consistent with fixed row z. No additional
real or external standardness is required. -/
theorem vp_local_input (e : FullMap N M) {w L H z : N.Domain}
    {x n : M.Domain} (clock : Turns W w L H)
    (zf : N.IsSetFunctionFromTo I z w w)
    (xf : M.IsSetFunctionFromTo J x (e.map w) (e.map w))
    (fixed : Re_d J (e.map L) x (e.map z))
    (nw : M.mem n (e.map w)) :
    ∃ a,N.IsSetFunctionFromTo I a w w ∧ Re_d I L a z ∧
      ∀ i,M.mem i n → ∀ q,Rd_entry_d i q (e.map a) ↔ Rd_entry_d i q x := by
  have bigclock := turns_image Z W e clock
  have ehw := bigclock.hw
  obtain ⟨n0,n0w,en⟩ := (e.full w n).mp nw
  subst n
  obtain ⟨p,pf,pc,_⟩ := ds_prefix_l J Z ehw xf nw
  obtain ⟨p0,ep⟩ := finite_natural_history_image Z W e clock.hw nw (fn0_of_function_l K pf)
  have pp : N.IsSetFunctionFromTo I p0 n0 w := function_down Z W e (ep.symm ▸ pf)
  obtain ⟨t,tf,tz,_⟩ := clock.join zf zf
  obtain ⟨a,af,ar⟩ := vp_overwrite_prefix W clock.hw n0w pp tf
  have ent i q f : Rd_entry_d i q f ↔ Rd_entry_d (e.map i) (e.map q) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i q f
  have eaf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full af
  have etf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full tf
  have ezf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full zf
  have etz := re_image Z W e clock.left.1 tf tz
  have read i q : Rd_entry_d i q (e.map a) ↔ M.mem i (e.map w) ∧
      ((M.mem i (e.map n0) ∧ Rd_entry_d i q p) ∨
        (¬ M.mem i (e.map n0) ∧ Rd_entry_d i q (e.map t))) := by
    constructor
    · intro iq
      obtain ⟨u,v,uv,rfl,rfl⟩ := (image_entries_l e.map e.full af.1.1 _ _).mp iq
      obtain ⟨uw,h⟩ := (ar u v).mp uv
      refine ⟨e.mem.mpr uw,h.imp ?_ ?_⟩
      · exact fun h=>⟨e.mem.mpr h.1,ep ▸ (ent u v p0).mp h.2⟩
      · exact fun h=>⟨fun un=>h.1 (e.mem.mp un),(ent u v t).mp h.2⟩
    · rintro ⟨iw,h⟩
      obtain ⟨u,uw,rfl⟩ := (e.full w i).mp iw
      rcases h with ⟨un,up⟩|⟨un,ut⟩
      · obtain ⟨u',v,uv,eu,eq⟩ := (image_entries_l e.map e.full pp.1.1 _ _).mp (ep.symm ▸ up)
        have ue := e.inj eu
        subst u'
        exact eq ▸ (ent u v a).mp ((ar u v).mpr ⟨uw,.inl ⟨e.mem.mp un,uv⟩⟩)
      · obtain ⟨u',v,uv,eu,eq⟩ := (image_entries_l e.map e.full tf.1.1 _ _).mp ut
        have ue := e.inj eu
        subst u'
        exact eq ▸ (ent u v a).mp ((ar u v).mpr ⟨uw,.inr ⟨fun h=>un (e.mem.mpr h),uv⟩⟩)
  have same i (in' : M.mem i (e.map n0)) q : Rd_entry_d i q (e.map a) ↔ Rd_entry_d i q x := by
    have iw := (ehw.isOrdinal K).transitive (e.map n0) nw i in'
    exact (read i q).trans ⟨fun ⟨_,h⟩=>h.elim (fun h=>((pc.2 i q).mp h.2).2) (fun h=>(h.1 in').elim),
      fun h=>⟨iw,.inl ⟨in',(pc.2 i q).mpr ⟨in',h⟩⟩⟩⟩
  have efix : Re_d J (e.map L) (e.map a) (e.map z) := by
    refine restrict_by (Z:=Z) bigclock.left.1 eaf ezf ?_
    intro i j q ij iq
    by_cases jn : M.mem j (e.map n0)
    · obtain ⟨u,iu,uq⟩ := (fixed.2 i q).mp iq
      obtain rfl := bigclock.left.1.1.2 i j u ij iu
      exact (same j jn q).mpr uq
    · obtain ⟨u,iu,uq⟩ := (etz.2 i q).mp iq
      obtain rfl := bigclock.left.1.1.2 i j u ij iu
      exact (read j q).mpr ⟨bigclock.left.1.output_mem_of_pairMember ij,.inr ⟨jn,uq⟩⟩
  obtain ⟨z',z'f,z're⟩ := re_exists_l I W clock.left.1 af
  have ez' := re_image Z W e clock.left.1 af z're
  have ezz := e.inj (re_unique_l J Z.1 ez' efix)
  exact ⟨a,af,ezz ▸ z're,same⟩

#print axioms vp_local_input
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
