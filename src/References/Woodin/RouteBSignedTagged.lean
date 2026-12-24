import RouteBCommonSigned

namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Descriptive InnerModel
open YesMetaZFC.SetTheory.LargeCardinal Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w R W P Q H z i T U : M.Domain}

set_predicate SignedPack / signedPack_m (w R W i Q H p) in M using Z, Z.1, I :=
  ⟪∃ T U, kpair0_sat_l(p,T,U) ∧ SignedAt(w,R,W,i,Q,H,T,U)⟫

/-- Countable choice is internal DC and selects both signs in one
packet, so the positive and negative table cannot drift apart. -/
theorem choose_signed_rows (hw : M.IsOmega w) (dc : Dc_d I w)
    (each : ∀ i, M.mem i w → ∃ T U, SignedAt Z w R W i Q H T U) :
    ∃ F G X, M.IsSetFunctionFromTo I F w X ∧ M.IsSetFunctionFromTo I G w X ∧
      (∀ i T, Rd_entry_d i T F → Tree_d H T) ∧
      (∀ i U, Rd_entry_d i U G → Tree_d H U) ∧
      ∀ i T U, Rd_entry_d i T F → Rd_entry_d i U G → SignedAt Z w R W i Q H T U := by
  obtainₛ X,pow := ⟪𝒫(H)⟫
  obtain ⟨V,prod⟩ := ZF.exists_cartesianProduct Z I X X
  obtainₛ D,un := ⟪w ∪ V⟫
  obtainₛ L,_lr,read := ⟪i,p ∈ D | i ∈ w ∧ p ∈ V ∧ SignedPack(w,R,W,i,Q,H,p)⟫ using I
  have tot i (iw : M.mem i w) : ∃ p, M.mem p V ∧ Rd_entry_d i p L := by
    obtain ⟨T,U,h⟩ := each i iw
    obtain ⟨p,ptu⟩ := I.total T U
    have pv := (prod p).mpr ⟨T,(pow T).mpr h.1.1,U,(pow U).mpr h.2.1.1,ptu⟩
    exact ⟨p,pv,(read i p).mpr ⟨(un i).mpr (.inl iw),(un p).mpr (.inr pv),iw,pv,T,U,ptu,h⟩⟩
  obtain ⟨B,bf,hit⟩ := dc_uniformize_l Z hw dc tot
  let b := fn0_function_l K bf
  have pack i p (ip : Rd_entry_d i p B) :
      ∃ T U, I.Codes p T U ∧ M.mem T X ∧ M.mem U X ∧ SignedAt Z w R W i Q H T U := by
    obtain ⟨_,_,_,pv,T,U,ptu,h⟩ := (read i p).mp (hit i p ip)
    exact ⟨T,U,ptu,(pow T).mpr h.1.1,(pow U).mpr h.2.1.1,h⟩
  obtainₛ (point) F,ff,rf := ⟪i ∈ w ↦ T ∈ X | ∃ p U, rd_entry0_sat_l(i,p,B) ∧ kpair0_sat_l(p,T,U)⟫ using I
  case value =>
    intro i iw
    obtain ⟨p,_,ip⟩ := b.2.2 i iw
    obtain ⟨T,U,ptu,tx,ux,_⟩ := pack i p ip
    refine ⟨T,tx,⟨p,U,ip,ptu⟩,?_⟩
    rintro S ⟨q,V,iq,qsv⟩
    obtain rfl := b.1.2 i p q ip iq
    exact (I.injective ptu qsv).1
  obtainₛ (point) G,gf,rg := ⟪i ∈ w ↦ U ∈ X | ∃ p T, rd_entry0_sat_l(i,p,B) ∧ kpair0_sat_l(p,T,U)⟫ using I
  case value =>
    intro i iw
    obtain ⟨p,_,ip⟩ := b.2.2 i iw
    obtain ⟨T,U,ptu,tx,ux,_⟩ := pack i p ip
    refine ⟨U,ux,⟨p,T,ip,ptu⟩,?_⟩
    rintro V ⟨q,S,iq,qsv⟩
    obtain rfl := b.1.2 i p q ip iq
    exact (I.injective ptu qsv).2
  have both i T U (it : Rd_entry_d i T F) (iu : Rd_entry_d i U G) :
      SignedAt Z w R W i Q H T U := by
    obtain ⟨_,p,V,ip,ptv⟩ := (rf i T).mp it
    obtain ⟨_,q,S,iq,qsu⟩ := (rg i U).mp iu
    obtain rfl := b.1.2 i p q ip iq
    obtain ⟨S',V',psv,_,_,h⟩ := pack i p ip
    obtain ⟨rfl,rfl⟩ := I.injective ptv psv
    obtain ⟨rfl,rfl⟩ := I.injective qsu ptv
    exact h
  refine ⟨F,G,X,ff,gf,?_,?_,both⟩
  · intro i T it
    obtain ⟨U,_,iu⟩ := gf.2.2 i (ff.input_mem_of_pairMember it)
    exact (both i T U it iu).1
  · intro i U iu
    obtain ⟨T,_,it⟩ := ff.2.2 i (gf.input_mem_of_pairMember iu)
    exact (both i T U it iu).2.1

/-- Assemble both projections for the same signed membership table.
Every actual real has exactly one digit at z, including a malformed
name. All such reals receive a negative projection if no positive row
is passed; no valid-name restriction is present. -/
theorem signed_tagged_projection (hw : M.IsOmega w) (zw : M.mem z w)
    (real : Baire_d I w R) (dc : Dc_d I w)
    (each : ∀ i, M.mem i w → ∃ P, SignedOn Z w R W i P) :
    ∃ P Q H T U E, M.IsOrdinal P ∧ M.IsCartesianProduct I Q w P ∧
      Fseq_space_d I w Q H ∧ Tree_d H T ∧ Tree_d H U ∧ M.MemberSubset E R ∧
      (∀ x, M.mem x E ↔ M.mem x R ∧ ∃ i, M.mem i w ∧ Rd_entry_d z i x ∧ Rd_entry_d i x W) ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q H T x ↔ M.mem x E)) ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q H U x ↔ ¬ M.mem x E)) := by
  obtain ⟨P,Q,H,op,prod,space,rows⟩ := common_signed_space Z hw each
  obtain ⟨F,G,X,ff,gf,ft,gu,both⟩ := choose_signed_rows Z hw dc rows
  obtain ⟨T,tt,yes⟩ := tagged_projection_union Z hw zw prod space ff.1 ft
  obtain ⟨U,uu,no⟩ := tagged_projection_union Z hw zw prod space gf.1 gu
  obtainₛ E,read := ⟪x ∈ R | ∃ i ∈ w, rd_entry0_sat_l(z,i,x) ∧ rd_entry0_sat_l(i,x,W)⟫
  refine ⟨P,Q,H,T,U,E,op,prod,space,tt,uu,fun x xe => ((read x).mp xe).1,read,?_,?_⟩
  · intro x xf
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    constructor
    · intro proj
      obtain ⟨i,V,iw,iv,zi,p⟩ := (yes x).mp proj
      obtain ⟨V',_,iv'⟩ := gf.2.2 i iw
      exact (read x).mpr ⟨xr,i,iw,zi,((both i V V' iv iv').2.2.1 x xr).mp p⟩
    · intro xe
      obtain ⟨_,i,iw,zi,ix⟩ := (read x).mp xe
      obtain ⟨V,_,iv⟩ := ff.2.2 i iw
      obtain ⟨V',_,iv'⟩ := gf.2.2 i iw
      exact (yes x).mpr ⟨i,V,iw,iv,zi,((both i V V' iv iv').2.2.1 x xr).mpr ix⟩
  · intro x xf
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    obtain ⟨i,iw,zi⟩ := xf.2.1 z zw
    constructor
    · intro proj xe
      obtain ⟨j,V,jw,jv,zj,p⟩ := (no x).mp proj
      obtain rfl := (fn0_function_l K xf).1.2 z i j zi zj
      obtain ⟨_,k,kw,zk,kx⟩ := (read x).mp xe
      obtain rfl := (fn0_function_l K xf).1.2 z i k zi zk
      obtain ⟨V',_,iv'⟩ := ff.2.2 i iw
      exact ((both i V' V iv' jv).2.2.2 x xr).mp p kx
    · intro bad
      obtain ⟨V,_,iv⟩ := ff.2.2 i iw
      obtain ⟨V',_,iv'⟩ := gf.2.2 i iw
      have miss : ¬ Rd_entry_d i x W := fun ix => bad ((read x).mpr ⟨xr,i,iw,zi,ix⟩)
      exact (no x).mpr ⟨i,V',iw,iv',zi,((both i V V' iv iv').2.2.2 x xr).mpr miss⟩

#print axioms choose_signed_rows
#print axioms signed_tagged_projection
end UltimateL.HODSeat.RouteB

