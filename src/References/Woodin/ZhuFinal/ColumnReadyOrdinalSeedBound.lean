import ColumnReadyBoundedLaSyntax
import ColumnOrdinalRealZFC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

/-- The actual two-parameter transitive seed of an ordinal packet P⊆κ
and one real is κ-small, with κ fixed in advance. Its pair anchor can
also be placed inside one small transitive set. -/
theorem vp_small_ordinal_real_seed {w κ P y S : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (sub : M.MemberSubset P κ) (yf : Fn0_d w w y)
    (seed : Seed (M:=M) P y S) :
    M.CardinalLessOrEqual I S κ ∧ ∃C,M.TransitiveSet C∧M.mem S C∧
      M.CardinalLessOrEqual I C κ := by
  obtain ⟨p,pa,tc⟩ := seed
  obtain ⟨T,h,tr,yt,fn,inj⟩ := actual_real_hc_zf Z hw yf
  have ct : M.CardinalLessOrEqual I T w :=
    ⟨h,fn0_function_l K fn,fun a b i ai bi=>
      inj a (fn.bound_l ai).1 b (fn.bound_l bi).1 i (fn.bound_l ai).2 ai bi⟩
  obtain ⟨Y,yr⟩ := KP.exists_unionOfTwo K T κ
  obtain ⟨V,vr⟩ := KP.exists_insert K Y P
  obtain ⟨C,cr⟩ := KP.exists_insert K V p
  have ytr : M.TransitiveSet Y := fun a ay b ba=>(yr b).mpr (((yr a).mp ay).elim
    (fun aT=>.inl (tr a aT b ba)) (fun ak=>.inr (kc.1.1.transitive a ak b ba)))
  have vtr : M.TransitiveSet V := fun a av b ba=>(vr b).mpr (.inl (((vr a).mp av).elim
    (fun ay=>ytr a ay b ba) (fun eq=>(yr b).mpr (.inr (sub b (eq ▸ ba))))))
  have ctr : M.TransitiveSet C := by
    intro a ac b ba
    refine (cr b).mpr (.inl ?_)
    rcases (cr a).mp ac with av|rfl
    · exact vtr a av b ba
    · exact ((pa b).mp ba).elim (fun eq=>(vr b).mpr (.inr eq))
        (fun eq=>(vr b).mpr (.inl ((yr b).mpr (.inl (eq.symm ▸ yt)))))
  have sC := tc.2.2 C ctr ((cr p).mpr (.inr rfl))
  obtain ⟨g,gi⟩ := ct
  obtain ⟨k,ki⟩ := kc.2
  have tk := ZF.exists_compositionInjection Z I gi ki
  have yc := ZF.infinite_union_two_l I Z hw kc tk (ZF.exists_inclusionInjection Z I (fun _ h=>h)) yr
  have cc := ZF.infinite_insert_l I Z hw kc (ZF.infinite_insert_l I Z hw kc yc vr) cr
  obtain ⟨e,ei⟩ := cc
  obtain ⟨d,di⟩ := ZF.exists_inclusionInjection Z I sC
  have size := ZF.exists_compositionInjection Z I di ei
  obtain ⟨D,ds⟩ := KP.exists_insert K S S
  have dtr : M.TransitiveSet D := fun u ud v vu=>(ds v).mpr (.inl (((ds u).mp ud).elim
    (fun us=>tc.1 u us v vu) (fun e=>e ▸ vu)))
  exact ⟨size,D,dtr,(ds S).mpr (.inr rfl),ZF.infinite_insert_l I Z hw kc size ds⟩

theorem vp_small_seed_and_object_support {w κ P y S a C : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (sub : M.MemberSubset P κ) (yf : Fn0_d w w y) (seed : Seed (M:=M) P y S)
    (ct : M.TransitiveSet C) (ac : M.mem a C) (sz : M.CardinalLessOrEqual I C κ) :
    ∃D,M.TransitiveSet D∧M.mem S D∧M.mem a D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨_,B,bt,sb,bs⟩ := vp_small_ordinal_real_seed Z hw kc sub yf seed
  obtain ⟨D,du⟩ := KP.exists_unionOfTwo K B C
  have dt : M.TransitiveSet D := fun x xd y yx=>(du y).mpr (((du x).mp xd).imp
    (fun xb=>bt x xb y yx) (fun xc=>ct x xc y yx))
  exact ⟨D,dt,(du S).mpr (.inl sb),(du a).mpr (.inr ac),ZF.infinite_union_two_l I Z hw kc bs sz du⟩

#print axioms vp_small_ordinal_real_seed
#print axioms vp_small_seed_and_object_support
end UltimateL.RouteCol

