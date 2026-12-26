import UBStrongCodeNonmaxSystem
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

structure VpRelabelCode (f C B L z E T C' B' L' z' E' T' : M.Domain) : Prop where
  cond : ∀ q r,Rd_entry_d q r f → (M.mem q C ↔ M.mem r C')
  dense : ∀ q r,Rd_entry_d q r f → (M.mem q B ↔ M.mem r B')
  zero : Rd_entry_d z z' f
  order : ∀ q s r t,Rd_entry_d q r f → Rd_entry_d s t f → (Rd_entry_d q s L ↔ Rd_entry_d r t L')
  incidence : ∀ q s r t,Rd_entry_d q r f → Rd_entry_d s t f → (Rd_entry_d q s E ↔ Rd_entry_d r t E')
  digits : ∀ q r k,Rd_entry_d q r f → (Rd_entry_d q k T ↔ Rd_entry_d r k T')

/-- Genuine relabelling by the actual ordinal bijection. No
projection equivalence is assumed; every condition, dense row,
order edge, bottom and digit incidence has the exact pulled value. -/
theorem vp_relabel_code {f Q δ C B L z E T : M.Domain}
    (fb : M.IsSetBijectionFromTo J f Q δ) (zQ : M.mem z Q) :
    ∃ C' B' L' z' E' T',VpRelabelCode f C B L z E T C' B' L' z' E' T' ∧
      ∀ r k,Rd_entry_d r k T' → ∃ q,Rd_entry_d q r f ∧ Rd_entry_d q k T := by
  obtainₛ C',cl := ⟪r ∈ δ | ∃ q ∈ C,rd_entry0_sat_l(q,r,f)⟫
  obtainₛ B',bl := ⟪r ∈ δ | ∃ q ∈ B,rd_entry0_sat_l(q,r,f)⟫
  obtain ⟨z',z'δ,zz'⟩ := fb.1.1.2.2 z zQ
  obtainₛ L',_rel,ll := ⟪r,t ∈ δ | ∃ q s,rd_entry0_sat_l(q,r,f) ∧ rd_entry0_sat_l(s,t,f) ∧ rd_entry0_sat_l(q,s,L)⟫ using J
  obtainₛ E',_rel,el := ⟪r,t ∈ δ | ∃ q s,rd_entry0_sat_l(q,r,f) ∧ rd_entry0_sat_l(s,t,f) ∧ rd_entry0_sat_l(q,s,E)⟫ using J
  obtainₛ U,u := ⟪⋃T⟫
  obtainₛ V,v := ⟪⋃U⟫
  obtainₛ W,wl := ⟪δ ∪ V⟫
  obtainₛ T',_rel,tl := ⟪r,k ∈ W | ∃ q,rd_entry0_sat_l(q,r,f) ∧ rd_entry0_sat_l(q,k,T)⟫ using J
  have digitV q k (qk : Rd_entry_d q k T) : M.mem k V := by
    obtain ⟨p,pqk,pt⟩ := qk
    obtain ⟨j,jp,kj⟩ := (kpair_union_l M pqk k).mpr (.inr rfl)
    exact (v k).mpr ⟨j,(u j).mpr ⟨p,pt,jp⟩,kj⟩
  refine ⟨C',B',L',z',E',T',⟨?_,?_,zz',?_,?_,?_⟩,fun r k rk=>((tl r k).mp rk).2.2⟩
  · intro q r qr
    exact ⟨fun qc=>(cl r).mpr ⟨fb.1.1.output_mem_of_pairMember qr,q,qc,qr⟩,
      fun rc=>by obtain ⟨_,q',q'C,q'r⟩ := (cl r).mp rc; exact fb.1.2 q' q r q'r qr ▸ q'C⟩
  · intro q r qr
    exact ⟨fun qb=>(bl r).mpr ⟨fb.1.1.output_mem_of_pairMember qr,q,qb,qr⟩,
      fun rb=>by obtain ⟨_,q',q'B,q'r⟩ := (bl r).mp rb; exact fb.1.2 q' q r q'r qr ▸ q'B⟩
  · intro q s r t qr st
    exact ⟨fun qs=>(ll r t).mpr ⟨fb.1.1.output_mem_of_pairMember qr,fb.1.1.output_mem_of_pairMember st,q,s,qr,st,qs⟩,
      fun rt=>by
        obtain ⟨_,_,q',s',q'r,s't,q's'⟩ := (ll r t).mp rt
        exact fb.1.2 q' q r q'r qr ▸ fb.1.2 s' s t s't st ▸ q's'⟩
  · intro q s r t qr st
    exact ⟨fun qs=>(el r t).mpr ⟨fb.1.1.output_mem_of_pairMember qr,fb.1.1.output_mem_of_pairMember st,q,s,qr,st,qs⟩,
      fun rt=>by
        obtain ⟨_,_,q',s',q'r,s't,q's'⟩ := (el r t).mp rt
        exact fb.1.2 q' q r q'r qr ▸ fb.1.2 s' s t s't st ▸ q's'⟩
  · intro q r k qr
    exact ⟨fun qk=>(tl r k).mpr ⟨(wl r).mpr (.inl (fb.1.1.output_mem_of_pairMember qr)),(wl k).mpr (.inr (digitV q k qk)),q,qr,qk⟩,
      fun rk=>by obtain ⟨_,_,q',q'r,q'k⟩ := (tl r k).mp rk; exact fb.1.2 q' q r q'r qr ▸ q'k⟩

#print axioms vp_relabel_code
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
