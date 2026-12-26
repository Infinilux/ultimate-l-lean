import UBBooleanBoundedDown
import UBRelativePayoffTransport
import UltimateL_WoodinGHCodedTransfer

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 5000000

/-- The *entire* ordinal-indexed family descends by a single
actual relation on δ×δ, not by a choice of separately descended rows. -/
theorem ordinal_code_family_down (e:FullMap N M) {w R δ θ : N.Domain}
    (hw:N.IsOmega w) (th:Theta I R θ) (dθ:N.mem δ θ)
    (inf:N.IsInfiniteCardinal I w δ)
    (upper:Baire_d J (e.map w) (e.map R)) (ad:AD_d J)
    {Q H :M.Domain}
    (hf:M.IsSetFunctionFromTo J H (e.map δ) Q)
    (rows:∀i A,Rd_entry_d i A H→M.MemberSubset A (e.map δ)):
    ∃ G P,N.IsSetFunctionFromTo I G δ P∧e.map G=H∧
      ∀i A,Rd_entry_d i A G→N.MemberSubset A δ := by
  have ord:=inf.1.1
  obtain ⟨z,_ze,zw⟩:=hw.1.1
  have wsub:N.MemberSubset w δ:=by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ord with eq|lt|gt
    · exact eq ▸ fun _ h=>h
    · exact ord.transitive.memberSubset lt
    · exact (ZF.cardinal_not_le_member_l I W (ZF.omega_cardinal_l I W hw) gt inf.2).elim
  have nz:∃i,N.mem i δ:=⟨z,wsub z zw⟩
  obtain ⟨n,nf,no⟩:=Classical.not_not.mp (show ¬¬∃ n,N.IsSetFunctionFromTo I n R δ∧N.IsSetSurjectiveOnto I n R δ from
    fun h=>th.2.2 δ dθ ⟨nz,h⟩)
  have io: M.IsOrdinal (e.map δ):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp ord
  have fn:=KP.kp_function_from_to_image_l k K e.map e.inj e.full nf
  have onto:=Wadge.move_onto W Z e.inj e.full no
  obtain ⟨D,dp⟩:=ZF.exists_cartesianProduct W I δ δ
  obtain ⟨id,idi,_⟩:=ZF.exists_identityBijection W I δ
  obtain ⟨j,ji⟩:=ZF.infinite_product_l I W hw inf ⟨id,idi⟩ ⟨id,idi⟩ dp
  obtain ⟨Pow,_,pow⟩:=gh_coded_powerset_ad Z k e upper ad io fn.1.2 onto ji
  let X:=e.map D
  have xp:M.IsCartesianProduct J X (e.map δ) (e.map δ):=image_product_l e.map e.inj e.full dp
  let d:=e.map δ
  obtainₛ T,tr:=⟪p∈X | ∃i∈d,∃b∈d,kpair0_sat_l(p,i,b)∧
    ∃S,rd_entry0_sat_l(i,S,H)∧b∈S⟫
  obtain ⟨t,_,et⟩:=(e.full Pow T).mp ((pow T).mpr (fun p pt=>((tr p).mp pt).1))
  obtainₛ P,pw:=⟪𝒫(δ)⟫
  obtainₛ (point) G,gf,gr:=⟪i∈δ ↦ A∈P | ∀b,b∈A ↔ b∈δ∧rd_entry0_sat_l(i,b,t)⟫ using I
  case value =>
    intro i ii
    obtainₛ A,ar:=⟪b∈δ | rd_entry0_sat_l(i,b,t)⟫
    exact ⟨A,(pw A).mpr (fun b ba=>((ar b).mp ba).1),ar,
      fun B br=>W.1.eq_of_same_members _ _ fun b=>(ar b).trans (br b).symm⟩
  have pairRead i b (ii:N.mem i δ) (bb:N.mem b δ):
      Rd_entry_d i b t↔∃A,Rd_entry_d (e.map i) A H∧M.mem (e.map b) A:=by
    constructor
    · intro ib
      obtain ⟨p,pib,pt⟩:=ib
      have ep:=image_kpair_l e.map e.full pib
      obtain ⟨_,i',_,b',_,p',A,ia,ba⟩:=(tr (e.map p)).mp (et ▸ e.mem.mpr pt)
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M p' ep
      exact ⟨A,ia,ba⟩
    · rintro ⟨A,ia,ba⟩
      obtain ⟨p,pib⟩:=I.total i b
      have ep:=image_kpair_l e.map e.full pib
      have pt: M.mem (e.map p) T:=(tr _).mpr ⟨(xp _).mpr ⟨e.map i,e.mem.mpr ii,e.map b,e.mem.mpr bb,ep⟩,
        e.map i,e.mem.mpr ii,e.map b,e.mem.mpr bb,ep,A,ia,ba⟩
      exact ⟨p,pib,e.mem.mp (et.symm ▸ pt)⟩
  have rowEq i A B (ia:Rd_entry_d i A G) (ib:Rd_entry_d (e.map i) B H):e.map A=B:=by
    apply Z.1.eq_of_same_members
    intro b
    constructor
    · intro ba
      obtain ⟨u,ua,rfl⟩:=(e.full A b).mp ba
      obtain ⟨ud,ut⟩:=(((gr i A).mp ia).2 u).mp ua
      obtain ⟨C,ic,uc⟩:=(pairRead i u (gf.input_mem_of_pairMember ia) ud).mp ut
      exact (hf.1.2 _ _ _ ic ib) ▸ uc
    · intro bb
      obtain ⟨u,ud,rfl⟩:=(e.full δ b).mp (rows _ _ ib b bb)
      exact e.mem.mpr ((((gr i A).mp ia).2 u).mpr
        ⟨ud,(pairRead i u (gf.input_mem_of_pairMember ia) ud).mpr ⟨B,ib,bb⟩⟩)
  have gimg:=KP.kp_function_from_to_image_l k K e.map e.inj e.full gf
  refine ⟨G,P,gf,?_,fun i A ia b ba=>((((gr i A).mp ia).2 b).mp ba).1⟩
  apply gimg.1.1.eq_of_pairMember_iff Z.1 hf.1.1
  intro i A
  constructor
  · intro ia
    obtain ⟨i',A',ia',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ia
    obtain ⟨B,_,ib⟩:=hf.2.2 (e.map i') (e.mem.mpr (gf.input_mem_of_pairMember ia'))
    exact (rowEq i' A' B ia' ib).symm ▸ ib
  · intro ia
    obtain ⟨i',ii,rfl⟩:=(e.full δ i).mp (hf.input_mem_of_pairMember ia)
    obtain ⟨A',_,ia'⟩:=gf.2.2 i' ii
    exact (rowEq i' A' A ia' ia) ▸ (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp ia'

#print axioms ordinal_code_family_down
end UltimateL.RouteCol
