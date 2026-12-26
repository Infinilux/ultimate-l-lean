import UBBooleanPayoffRead
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem rank_fields_down (e : FullMap N M) (inner : Im_d e.map)
    {w μ Q : N.Domain} {R B P g F A E C D H δ z : M.Domain}
    (hw : N.IsOmega w) (real : Baire_d I (e.map w) R)
    (oμ : N.IsOrdinal μ) (wμ : N.MemberSubset w μ) (words : Fseq_space_d J w w Q)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (diag : SmallDiagram (e.map μ) (e.map Q) A E C D)
    (oδ : M.IsOrdinal δ) (δμ : M.MemberSubset δ (e.map μ)) (zδ : M.mem z δ)
    (hfn : M.IsSetFunctionFromTo I H δ A)
    (map : Map (M:=M) (e.map w) R F) :
    ∃ a e' c d h δ' z' O : N.Domain,
      e.map a=A ∧ e.map e'=E ∧ e.map c=C ∧ e.map d=D ∧ e.map h=H ∧ e.map δ'=δ ∧ e.map z'=z ∧
      Wf_rel_d a e' ∧ (∀ p, N.mem p O → ∃ s j, KPair_d N p s j ∧ (∃ n, N.mem n w ∧ Fn0_d n w s) ∧ ∃ i v, N.mem i w ∧ N.mem v w ∧ KPair_d N j i v) ∧
      ∀ x y, M.mem x R → M.mem y R → Rd_entry_d x y F →
        ∀ i v, Rd_entry_d i v y ↔ ReadResponse (e.map O) x i v := by
  -- Keep the existing public parameter for compatibility.
  have _ := B
  have _ := P
  have _ := g
  obtain ⟨a,e',c,d,ea,ee,ec,ed,wf⟩ := small_diagram_fields_down Z W e hw oμ wμ words powers diag
  obtain ⟨δ',eδ⟩ := inner.ord δ oδ
  obtain ⟨z',z'δ,ez⟩ := (e.full δ' z).mp (eδ.symm ▸ zδ)
  obtain ⟨id,idb⟩ := ZF.exists_identityBijection W J μ
  have μle : N.CardinalLessOrEqual J μ μ := ⟨id,idb.1⟩
  obtain ⟨h,eh⟩ := bounded_product_down Z W e hw oμ wμ powers μle μle (A:=H) (fun p hp=>by
    obtain ⟨i,t,pt⟩ := hfn.1.1 p hp
    exact ⟨i,t,δμ i (hfn.input_mem_of_pairMember ⟨p,pt,hp⟩),
      diag.small t (hfn.output_mem_of_pairMember ⟨p,pt,hp⟩),pt⟩)
  obtain ⟨P0,pp⟩ := ZF.exists_cartesianProduct W J w w
  have pp' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pp
  have Q' := image_fseq_l W Z e.map e.inj e.full hw real.1 words
  obtain ⟨O,sub,read⟩ := continuous_response_code Z real Q' pp' map
  obtain ⟨O',eO⟩ := response_fields_down Z W e hw oμ wμ words pp powers sub
  have ty p (po : N.mem p O') : ∃ s j, KPair_d N p s j ∧ (∃ n, N.mem n w ∧ Fn0_d n w s) ∧
      ∃ i v, N.mem i w ∧ N.mem v w ∧ KPair_d N j i v := by
    obtain ⟨s,j,sQ,jP,sj⟩ := sub (e.map p) (eO ▸ e.mem.mpr po)
    obtain ⟨s',s'Q,rfl⟩ := (e.full Q s).mp sQ
    obtain ⟨j',j'P,rfl⟩ := (e.full P0 j).mp jP
    obtain ⟨n,nw,sf⟩ := (words s').mp s'Q
    obtain ⟨i,iw,v,vw,iv⟩ := (pp j').mp j'P
    exact ⟨s',j',(image_kpair_iff_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mpr sj,⟨n,nw,fn0_of_function_l (ZF.modelsKP W) sf⟩,i,v,iw,vw,iv⟩
  exact ⟨a,e',c,d,h,δ',z',O',ea,ee,ec,ed,eh,eδ,ez,wf,ty,eO.symm ▸ read⟩

#print axioms rank_fields_down
end UltimateL.HODSeat.UBScaleSource
