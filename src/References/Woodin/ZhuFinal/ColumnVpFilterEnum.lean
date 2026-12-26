import ColumnVpGameDetermined
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpHEntry / vpHEntry_m (play h i p) in M :=
  ⟪∃ n,rd_entry0_sat_l(i,n,h) ∧ rd_entry0_sat_l(n,p,play)⟫

include Z in
theorem vp_hentry_total {w Q play h i : M.Domain}
    (pf : M.IsSetFunctionFromTo J play w Q) (hf : M.IsSetFunctionFromTo J h w w) (iw : M.mem i w) :
    ∃ p,M.mem p Q ∧ VpHEntry (M:=M) play h i p := by
  obtain ⟨n,nw,in'⟩ := hf.2.2 i iw
  obtain ⟨p,pQ,np⟩ := pf.2.2 n nw
  exact ⟨p,pQ,n,in',np⟩

include Z in
theorem vp_hentry_unique {w Q play h i p q : M.Domain}
    (pf : M.IsSetFunctionFromTo J play w Q) (hf : M.IsSetFunctionFromTo J h w w)
    (hp : VpHEntry (M:=M) play h i p) (hq : VpHEntry (M:=M) play h i q) : p=q := by
  obtain ⟨n,in',np⟩ := hp
  obtain ⟨m,im,mq⟩ := hq
  obtain rfl := hf.1.2 _ _ _ in' im
  exact pf.1.2 _ _ _ np mq

include Z in
theorem vp_filter_index_enumeration {w Q play P H : M.Domain}
    (pf : M.IsSetFunctionFromTo J play w Q) (pr : VpPlayRange (M:=M) w play P)
    (sub : M.MemberSubset H P) (nonempty : ∃ p,M.mem p H) :
    ∃ h,M.IsSetFunctionFromTo J h w w ∧
      ∀ p,M.mem p H ↔ ∃ i,M.mem i w ∧ VpHEntry (M:=M) play h i p := by
  obtain ⟨p0,pH⟩ := nonempty
  obtain ⟨i0,i0w,i0p⟩ := (pr p0).mp (sub p0 pH)
  obtainₛ (point) h,hf,hr := ⟪i ∈ w ↦ j ∈ w | j ∈ w ∧
    ((j=i ∧ ∃ p ∈ H,rd_entry0_sat_l(i,p,play)) ∨
     (j=i0 ∧ ∀ p ∈ H,¬ rd_entry0_sat_l(i,p,play)))⟫ using J
  case total =>
    intro i iw
    by_cases hit : ∃ p,M.mem p H ∧ Rd_entry_d i p play
    · exact ⟨i,iw,.inl ⟨rfl,hit⟩⟩
    · exact ⟨i0,i0w,.inr ⟨rfl,fun p ph ip=>hit ⟨p,ph,ip⟩⟩⟩
  case unique =>
    intro i iw n m ⟨_,a⟩ ⟨_,b⟩
    rcases a with ⟨rfl,p,ph,ip⟩|⟨rfl,no⟩
    · rcases b with ⟨rfl,_,_,_⟩|⟨_,no⟩
      · rfl
      · exact (no p ph ip).elim
    · rcases b with ⟨_,p,ph,ip⟩|⟨rfl,_⟩
      · exact (no p ph ip).elim
      · rfl
  refine ⟨h,hf,fun p=>⟨?_,?_⟩⟩
  · intro ph
    obtain ⟨i,iw,ip⟩ := (pr p).mp (sub p ph)
    exact ⟨i,iw,i,(hr i i).mpr ⟨iw,iw,.inl ⟨rfl,p,ph,ip⟩⟩,ip⟩
  · rintro ⟨i,iw,n,in',np⟩
    rcases ((hr i n).mp in').2.2 with ⟨rfl,q,qh,iq⟩|⟨rfl,_⟩
    · exact (pf.1.2 _ _ _ np iq).symm ▸ qh
    · exact (pf.1.2 _ _ _ np i0p).symm ▸ pH

#print axioms vp_filter_index_enumeration
end UltimateL.RouteCol
