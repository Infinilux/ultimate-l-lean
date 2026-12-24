import RouteBFixedPresented
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_predicate NativeRedBy / nativeRedBy_m (w R B C h) in M using Z.1 :=
  ⟪WadgeMap(w,R,h) ∧ ∀x ∈ R, ∀ y ∈ R,rd_entry0_sat_l(x,y,h) → (x ∈ B ↔ y ∈ C)⟫

set_option maxHeartbeats 1800000 in
theorem reduce_first_digit_paste {w R z D U C E : M.Domain}
   (real : Baire_d J w R) (dc : Dc_d J w) (zero : ∀ k,¬ M.mem k z) (zw : M.mem z w)
   (df : M.IsSetFunctionFromTo J D w U)
   (red : ∀ i B, Rd_entry_d i B D → WadgeRed w R B C)
   (same : ∀ i B x,M.mem x R → Rd_entry_d z i x → Rd_entry_d i B D →
       (M.mem x E ↔ M.mem x B)) : WadgeRed w R E C := by
  obtainₛ P,prod := ⟪R × R⟫ using J
  obtainₛ T,pow := ⟪𝒫(P)⟫
  obtainₛ V,un := ⟪w ∪ T⟫
  obtainₛ A,_rel,read := ⟪i,h ∈ V | ∃ B ∈ U,rd_entry0_sat_l(i,B,D) ∧ NativeRedBy(w,R,B,C,h)⟫ using J
  obtain ⟨F,ff,got⟩ := dc_uniformize_l Z real.1 dc (X:=T) (R:=A) (by
    intro i iw
    obtain ⟨B,bU,iB⟩ := df.2.2 i iw
    obtain ⟨h,hm,rel⟩ := red i B iB
    have ht := (pow h).mpr (fun p hp => (prod p).mpr (hm.1.1 p hp))
    exact ⟨h,ht,(read i h).mpr ⟨(un i).mpr (.inl iw),(un h).mpr (.inr ht),B,bU,iB,hm,rel⟩⟩)
  have facet i B h (iB : Rd_entry_d i B D) (ih : Rd_entry_d i h F) : NativeRedBy w R B C h := by
    obtain ⟨_,_,B',_,iB',hm⟩ := (read i h).mp (got i h ih)
    exact df.1.2 i B' B iB' iB ▸ hm
  obtainₛ (point) h,hf,law := ⟪x ∈ R ↦ y ∈ R | ∃ i ∈ w,∃ v ∈ T,
      rd_entry0_sat_l(z,i,x) ∧ rd_entry0_sat_l(i,v,F) ∧ rd_entry0_sat_l(x,y,v)⟫ using J
  case value =>
    intro x xr
    let xf := fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨i,iw,zi⟩ := xf.2.1 z zw
    obtain ⟨v,vt,iv⟩ := ff.2.1 i iw
    obtain ⟨B,_,iB⟩ := df.2.2 i iw
    have loc := facet i B v iB iv
    obtain ⟨y,yr,xy⟩ := loc.1.1.2.1 x xr
    refine ⟨y,yr,⟨i,iw,v,vt,zi,iv,xy⟩,?_⟩
    rintro y' ⟨i',_,v',_,zi',iv',xy'⟩
    obtain rfl := ((real.2 x).mp xr).1.2 z i i' zi zi'
    obtain rfl := (fn0_function_l K ff).1.2 i v v' iv iv'
    exact (fn0_function_l K loc.1.1).1.2 x y y' xy xy'
  refine ⟨h,⟨fn0_of_function_l K hf,?_⟩,?_⟩
  · intro x xr y yr xy k kw
    obtain ⟨_,i,iw,v,_,zi,iv,vxy⟩ := (law x y).mp xy
    obtain ⟨B,_,iB⟩ := df.2.2 i iw
    obtain ⟨n,nw,nb⟩ := (facet i B v iB iv).1.2 x xr y yr vxy k kw
    obtain ⟨m,mn,mw⟩ := real.1.1.2 n nw
    have zm : M.mem z m := by
      rcases KP.ordinal_trichotomy_l K ((real.1.isOrdinal K).mem zw) ((real.1.isOrdinal K).mem nw) with eq|zn|nz
      · exact eq.symm ▸ mn.predecessor_mem
      · exact (mn z).mpr (.inl zn)
      · exact (zero n nz).elim
    refine ⟨m,mw,?_⟩
    intro u ur y' yr' uy near
    obtain ⟨_,i',_,v',_,zi',iv',vu⟩ := (law u y').mp uy
    obtain rfl := ((real.2 u).mp ur).1.2 z i i' (near z zm i zi) zi'
    obtain rfl := (fn0_function_l K ff).1.2 i v v' iv iv'
    exact nb u ur y' yr' vu (fun a an b ab => near a ((mn a).mpr (.inl an)) b ab)
  · intro x xr y yr xy
    obtain ⟨_,i,iw,v,_,zi,iv,vxy⟩ := (law x y).mp xy
    obtain ⟨B,_,iB⟩ := df.2.2 i iw
    exact (same i B x xr zi iB).trans ((facet i B v iB iv).2 x xr y yr vxy)

#print axioms reduce_first_digit_paste
end UltimateL.RouteA

