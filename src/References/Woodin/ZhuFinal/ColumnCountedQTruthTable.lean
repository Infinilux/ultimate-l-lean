-- Recovered essential dependency of the post-rollback actual inverse path.
-- This is a narrowed rederivation, not the lost exact original module.
import ColumnFixedMarkerHC
import UltimateL_WoodinGHHullCount
import YesMetaZFC.SetTheory.TransitiveClosure
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CountableLimit

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing InnerModel.Relative Pmax
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

include Z in
/-- An actual countable set of actual HC elements is HC under ZF+DC.
The selected transitive closures are canonical, and only their actual
countably indexed injections use DC. -/
theorem counted_set_of_hc {w A:M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w) (ct:M.CardinalLessOrEqual J A w)
    (members:∀x,M.mem x A→HCActual (M:=M) w x):HCActual (M:=M) w A:=by
  obtain ⟨o,_,ow⟩:=hw.1.1
  obtain ⟨id,ii⟩:=ZF.exists_identityBijection Z J w
  have oh:HCActual (M:=M) w o:=⟨w,id,(hw.isOrdinal K).transitive,ow,
    fn0_of_function_l K ii.1.1,fun a _ b _ i _ ai bi=>ii.1.2 a b i ai bi⟩
  obtain ⟨B,br⟩:=KP.exists_insert K A o
  have bc:=ZF.countable_insert_l J Z hw ct br
  have bh x (xb:M.mem x B):HCActual (M:=M) w x:=
    ((br x).mp xb).elim (members x) (fun eq=>eq.symm ▸ oh)
  obtain ⟨g,gf,go⟩:=countable_surjection_zf_l Z bc ⟨o,(br o).mpr (.inr rfl)⟩
  let φ:BinarySchema 1:=⟨closedₛ tc_m (.bound 1) .newest⟩
  let ρ:Env M 1:=⟨fun _=>w,fun _=>w⟩
  have read x T:φ.denote ρ x T↔Tc_d (M:=M) x T:=by
    exact tc_sat_l ((ρ.push x).push T) (.bound 1) .newest
  obtain ⟨Q,qr⟩:=ZF.collection_exists_d Z φ ρ B (fun x _=>by
    obtain ⟨T,tc⟩:=ZF.tc_exists_l J Z x
    exact ⟨T,(read x T).mpr tc⟩)
  obtainₛ P,pr:=⟪T∈Q | ∃ x∈B,Tc_d(x,T)⟫
  have support x (xb:M.mem x B):∃T,M.mem T P∧Tc_d (M:=M) x T:=by
    obtain ⟨T,TQ,xt⟩:=qr x xb
    exact ⟨T,(pr T).mpr ⟨TQ,x,xb,(read x T).mp xt⟩,(read x T).mp xt⟩
  have pc T (TP:M.mem T P):M.CardinalLessOrEqual J T w:=by
    obtain ⟨_,x,xb,tc⟩:=(pr T).mp TP
    obtain ⟨V,h,tr,xv,hf,hi⟩:=bh x xb
    obtain ⟨f,ff⟩:=ZF.exists_inclusionInjection Z J (tc.2.2 V tr xv)
    have hj:M.IsSetInjectionFromTo J h V w:=⟨fn0_function_l K hf,fun a b n an bn=>
      hi a (hf.bound_l an).1 b (hf.bound_l bn).1 n (hf.bound_l an).2 an bn⟩
    exact ZF.exists_compositionInjection Z J ff hj
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ T∈P | ∃x∈B,rd_entry0_sat_l(i,x,g)∧Tc_d(x,T)⟫ using J
  case value =>
    intro i iw
    obtain ⟨x,xb,ix⟩:=gf.2.2 i iw
    obtain ⟨T,TP,xt⟩:=support x xb
    refine ⟨T,TP,⟨x,xb,ix,xt⟩,?_⟩
    rintro U ⟨y,yb,iy,yu⟩
    obtain rfl:=gf.1.2 i y x iy ix
    exact tc_unique_l Z.1 xt yu
  have onto:M.IsSetSurjectiveOnto J F w P:=by
    intro T TP
    obtain ⟨_,x,xb,xt⟩:=(pr T).mp TP
    obtain ⟨i,iw,ix⟩:=go x xb
    exact ⟨i,iw,(fr i T).mpr ⟨iw,x,xb,ix,xt⟩⟩
  obtain ⟨U,ur⟩:=KP.exists_union K P
  have un:Cc_union_d J F U:=by
    intro a
    exact (ur a).trans ⟨fun ⟨T,TP,at'⟩=>by
      obtain ⟨i,_,it⟩:=onto T TP
      exact ⟨i,T,it,at'⟩,fun ⟨i,T,it,at'⟩=>⟨T,ff.output_mem_of_pairMember it,at'⟩⟩
  have uc:=gh_hull_union_countable Z hw dc ff pc un
  have ut:M.TransitiveSet U:=by
    intro x xu y yx
    obtain ⟨T,TP,xt⟩:=(ur x).mp xu
    obtain ⟨_,a,ab,tc⟩:=(pr T).mp TP
    exact (ur y).mpr ⟨T,TP,tc.1 x xt y yx⟩
  have au:M.MemberSubset A U:=by
    intro x xa
    obtain ⟨T,TP,tc⟩:=support x ((br x).mpr (.inl xa))
    exact (ur x).mpr ⟨T,TP,tc.2.1⟩
  obtain ⟨V,vr⟩:=KP.exists_insert K U A
  have vt:M.TransitiveSet V:=by
    intro x xv y yx
    exact (vr y).mpr (.inl (((vr x).mp xv).elim
      (fun xu=>ut x xu y yx) (fun eq=>au y (eq ▸ yx))))
  obtain ⟨h,hi⟩:=ZF.countable_insert_l J Z hw uc vr
  exact ⟨V,h,vt,(vr A).mpr (.inr rfl),fn0_of_function_l K hi.1,
    fun a _ b _ n _ an bn=>hi.2 a b n an bn⟩

#print axioms counted_set_of_hc
end UltimateL.RouteCol
