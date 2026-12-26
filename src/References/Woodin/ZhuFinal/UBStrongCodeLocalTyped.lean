import UBStrongCodePushforward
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
set_option maxHeartbeats 1900000

theorem vp_canonical_code_typed {S A w a b l z E T : M.Domain}
    (c : VpCanonicalCode Z S A w a b l z E T) :
    M.IsOrdinal a ∧ M.IsOrdinal b ∧ M.mem z a ∧
    (∀ i,M.mem i a → Rd_entry_d i z l → i=z) ∧
    ∀ i k,Rd_entry_d i k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m := by
  obtain ⟨C,L,z',F,U,q,r,f,g,raw,ce,fe,maps⟩ := c
  have ff := ce.1.2.1
  have za := ff.1.1.input_mem_of_pairMember maps.1
  obtain ⟨carrier,law,⟨O,empty,bottom⟩,fam,name⟩ := raw
  have order := vp_order_valid Z carrier law bottom empty
  refine ⟨ce.1.1,fe.1.1,za,?_,?_⟩
  · intro i ia iz
    obtain ⟨p,r,ip,zr,pr⟩ := (maps.2.1 i z).mp iz
    have eq := ff.1.1.1.2 z r z' zr maps.1
    subst r
    have same := order.zero p (ff.1.1.output_mem_of_pairMember ip) pr
    exact ff.1.2 i z z' (same ▸ ip) maps.1
  · intro i k ik
    obtain ⟨p,ip,pk⟩ := (maps.2.2.2.1 i k).mp ik
    obtain ⟨n,m,pair,yes⟩ := (name.1 p k).mp pk
    exact ⟨n,m,yes.2.1,yes.2.2.1,pair⟩

variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

/- Existing local output produces the same actual real under any
full inclusion. All universal quantifiers of the actual filter and
digit checks are recovered from the finite-set membership map. -/
include Z W in
theorem vp_index_output_image {a b l z E T y : N.Domain}
    (out : VpIndexOutput a b l z E T y) :
    VpIndexOutput (e.map a) (e.map b) (e.map l) (e.map z) (e.map E) (e.map T) (e.map y) := by
  obtain ⟨H,filter,hits,digits⟩ := out
  have ent p q A := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 p q A
  refine ⟨e.map H,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro p pH
    obtain ⟨p',p'H,rfl⟩ := (e.full H p).mp pH
    exact e.mem.mpr (filter.1 p' p'H)
  · exact fun h=>filter.2.1 (e.mem.mp h)
  · obtain ⟨p,pH⟩ := filter.2.2.1
    exact ⟨e.map p,e.mem.mpr pH⟩
  · intro p pH q qa pq
    obtain ⟨p',p'H,rfl⟩ := (e.full H p).mp pH
    obtain ⟨q',q'a,rfl⟩ := (e.full a q).mp qa
    exact e.mem.mpr (filter.2.2.2.1 p' p'H q' q'a ((ent p' q' l).mpr pq))
  · intro p pH q qH
    obtain ⟨p',p'H,rfl⟩ := (e.full H p).mp pH
    obtain ⟨q',q'H,rfl⟩ := (e.full H q).mp qH
    obtain ⟨r,rH,rp,rq⟩ := filter.2.2.2.2 p' p'H q' q'H
    exact ⟨e.map r,e.mem.mpr rH,(ent r p' l).mp rp,(ent r q' l).mp rq⟩
  · intro i ib
    obtain ⟨i',i'b,rfl⟩ := (e.full b i).mp ib
    obtain ⟨j,jH,ij⟩ := hits i' i'b
    exact ⟨e.map j,e.mem.mpr jH,(ent i' j E).mp ij⟩
  · intro k
    constructor
    · intro ky
      obtain ⟨k',k'y,rfl⟩ := (e.full y k).mp ky
      obtain ⟨j,jH,jk⟩ := (digits k').mp k'y
      exact ⟨e.map j,e.mem.mpr jH,(ent j k' T).mp jk⟩
    · rintro ⟨j,jH,jk⟩
      obtain ⟨j',j'H,rfl⟩ := (e.full H j).mp jH
      obtain ⟨j'',k',jk',eqJ,eqK⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full jk
      have eq := e.inj eqJ
      subst j''
      exact eqK ▸ e.mem.mpr ((digits k').mpr ⟨j',j'H,jk'⟩)

#print axioms vp_canonical_code_typed
#print axioms vp_index_output_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
