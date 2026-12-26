import UBFixedHCActualExtension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2000000

theorem vp_baire_not_counted {w R : M.Domain}
    (real : Baire_d I w R) : ¬ M.CardinalLessOrEqual I R w := by
  rintro ⟨j,ji⟩
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨o,so,ow⟩ := real.1.1.2 z zw
  have ne : z≠o := fun e=>ze z (e.symm ▸ so.predecessor_mem)
  obtainₛ (point) r,rf,rr := ⟪i∈w ↦ k∈w |
    (k=o ∧ ∃y∈R,rd_entry0_sat_l(y,i,j) ∧ rd_entry0_sat_l(i,z,y)) ∨
    (k=z ∧ ¬∃y∈R,rd_entry0_sat_l(y,i,j) ∧ rd_entry0_sat_l(i,z,y))⟫ using I
  case value =>
    intro i iw
    by_cases h : ∃y,M.mem y R∧Rd_entry_d y i j∧Rd_entry_d i z y
    · exact ⟨o,ow,.inl ⟨rfl,h⟩,fun v p=>p.elim (fun v=>v.1.symm) (fun v=>(v.2 h).elim)⟩
    · exact ⟨z,zw,.inr ⟨rfl,h⟩,fun v p=>p.elim (fun v=>(h v.2).elim) (fun v=>v.1.symm)⟩
  have rR := (real.2 r).mpr rf
  obtain ⟨i,iw,ri⟩ := ji.1.2.2 r rR
  obtain ⟨k,kw,ik⟩ := rf.2.2 i iw
  obtain ⟨_,law⟩ := (rr i k).mp ik
  rcases law with ⟨ko,y,yr,yi,iz⟩|⟨kz,none⟩
  · have eq := ji.2 r y i ri yi
    subst y
    have eq' := rf.1.2 i k z ik iz
    exact ne (eq'.symm.trans ko)
  · exact none ⟨r,rR,ri,kz ▸ ik⟩

/-- Every literal member of an internally HC model is internally HC. -/
theorem vp_member_of_hc {w B a : M.Domain}
    (hc : HCActual (M:=M) w B) (ab : M.mem a B) : HCActual (M:=M) w a := by
  obtain ⟨T,h,tt,bT,hf,hi⟩ := hc
  exact ⟨T,h,tt,tt B bT a ab,hf,hi⟩

/-- A union of any actual internally HC models cannot contain the full
ambient real set as a member; this is already a barrier in ZF alone. -/
theorem vp_literal_hc_union_no_real_anchor {w R U C : M.Domain}
    (real : Baire_d I w R) (un : M.IsUnionOf C U)
    (hc : ∀ B,M.mem B U→HCActual (M:=M) w B) : ¬ M.mem R C := by
  intro rc
  obtain ⟨B,bu,rb⟩ := (un R).mp rc
  exact vp_baire_not_counted Z real (vp_hc_actual_countable Z (vp_member_of_hc (hc B bu) rb))

/-- The class union of all passing HC candidates is exactly HC.
The designated real object may vary between candidates. -/
theorem vp_all_literal_fixed_candidates_union_hc {w R θ A S x y H : M.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (th : Theta I R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (all : ∀z,La_d S z) (xr : M.mem x R) (od : Od_d x)
    (hr : M.MemberSubset H R) (cnt : M.CardinalLessOrEqual I H w) (xh : M.mem x H) :
    HCActual (M:=M) w y ↔
      ∃C R' S' A',M.TransitiveSet C∧HCActual (M:=M) w C∧M.mem y C∧
          Seed (M:=M) A' R' S'∧M.MemberSubset A' R'∧M.mem w C∧
          (∀r,M.mem r R'↔M.mem r C∧Fn0_d w w r)∧
          M.MemberSubset H R'∧M.MemberSubset R' R∧M.mem R' C∧
          (∃sC : M.mem S' C,GhReadyAt (M:=M) S' C sC)∧
          GhNativeRootDecoder (M:=M) C x decode := by
  constructor
  · rintro ⟨T,h,tt,yt,hf,hi⟩
    obtain ⟨B,bu⟩ := KP.exists_insert K T T
    have bt : M.TransitiveSet B := fun a ab v va=>(bu v).mpr (.inl (((bu a).mp ab).elim
      (fun at' =>tt a at' v va) (fun e=>e ▸ va)))
    have ti : M.IsSetInjectionFromTo I h T w := ⟨fn0_function_l K hf,
      fun a b i ai bi=>hi a ((fn0_function_l K hf).input_mem_of_pairMember ai)
        b ((fn0_function_l K hf).input_mem_of_pairMember bi) i
        ((fn0_function_l K hf).output_mem_of_pairMember ai) ai bi⟩
    obtain ⟨i,ii⟩ := ZF.countable_insert_l I Z real.1 ⟨h,ti⟩ bu
    obtain ⟨D,du⟩ := KP.exists_insert K B B
    have dt : M.TransitiveSet D := fun a ad v va=>(du v).mpr (.inl (((du a).mp ad).elim
      (fun ab=>bt a ab v va) (fun e=>e ▸ va)))
    obtain ⟨k,ki⟩ := ZF.countable_insert_l I Z real.1 ⟨i,ii⟩ du
    have hcB : HCActual (M:=M) w B := ⟨D,k,dt,(du B).mpr (.inr rfl),fn0_of_function_l K ki.1,
      fun a _ b _ i _ ai bi=>ki.2 a b i ai bi⟩
    obtain ⟨C,R',S',X,F,A',ct,cc,bc,sub,sd,asub,wc,rr,hR,rs,rC,mc,ready,root,_⟩ :=
      vp_fixed_hc_literal_extension Z real dc th ar seed all xr od hr cnt xh bt hcB
    exact ⟨C,R',S',A',ct,cc,sub y ((bu y).mpr (.inl yt)),sd,asub,wc,rr,hR,rs,rC,ready,root⟩
  · rintro ⟨C,R',S',A',ct,cc,yc,_⟩
    exact vp_member_of_hc cc yc

#print axioms vp_baire_not_counted
#print axioms vp_member_of_hc
#print axioms vp_literal_hc_union_no_real_anchor
#print axioms vp_all_literal_fixed_candidates_union_hc
end UltimateL.RouteCol
