import UBOrdinalPacketTypesDown
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)
include Z W in
theorem root_packet_decode (e : FullMap N M) (inner : Im_d e.map)
    {S₀ : N.Domain} {w μ A E C L p ce cl pr H n bnd : M.Domain}
    (on : M.IsOrdinal n) (obnd : M.IsOrdinal bnd)
    (bd : ∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd)
    (seq : Wt_seq_d I (fun i : Fin 6=>[μ,A,C,ce,cl,pr].get i) H)
    (packet : RootPacket Z w μ A E C L p ce cl pr H n (e.map S₀)) :
    ∃ w₀ μ₀ A₀ E₀ C₀ L₀ p₀ ce₀ cl₀ pr₀ H₀ n₀ : N.Domain,
      RootPacket W w₀ μ₀ A₀ E₀ C₀ L₀ p₀ ce₀ cl₀ pr₀ H₀ n₀ S₀ ∧
      e.map w₀=w ∧ e.map μ₀=μ ∧ e.map A₀=A ∧ e.map E₀=E ∧ e.map C₀=C ∧ e.map L₀=L ∧
      e.map p₀=p := by
  obtain ⟨hw,oμ,nn,⟨hf,hd,ord,tab⟩,s0,s1,s2,s3,s4,s5,eCode,lCode,et,lt,ps⟩ := packet
  obtain ⟨H₀,n₀,rows₀,nn₀,hd',hf₀,hd₀,seq₀,tab₀,eq,hr⟩ :=
    ordinal_finite_table_decode Z W e inner nn on obnd seq hf hd bd tab
  let μ₀ := rows₀ 0
  have eμ : e.map μ₀=μ := hr 0
  let A₀ := rows₀ 1
  have eA : e.map A₀=A := hr 1
  let C₀ := rows₀ 2
  have eC : e.map C₀=C := hr 2
  let ce₀ := rows₀ 3
  have ece : e.map ce₀=ce := hr 3
  let cl₀ := rows₀ 4
  have ecl : e.map cl₀=cl := hr 4
  let pr₀ := rows₀ 5
  have epr : e.map pr₀=pr := hr 5
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  have ew := (image_omega_kp_l e.map e.inj e.full W K hw₀).eq_l Z.1 hw
  have oμ₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (eμ.symm ▸ oμ)
  obtain ⟨E₀,eE,eCode0⟩ := pair_rel_decode Z W e oμ₀ (T:=E) (fun t tt=>by obtain ⟨a,am,b,bm,ab⟩ := et t tt; exact ⟨a,b,eμ.symm ▸ am,eμ.symm ▸ bm,ab⟩) (ece.symm ▸ eCode)
  obtain ⟨Q₀,qs⟩ := ZF.fseq_space_exists_l J W hw₀ w₀
  have qImg := image_fseq_l W Z e.map e.inj e.full hw₀ (ew.symm ▸ hw) qs
  have lsub t (tt : M.mem t L) : ∃ a s, M.mem a (e.map μ₀) ∧ M.mem s (e.map Q₀) ∧ KPair_d M t a s := by
    obtain ⟨a,am,s,as0,n,nw,sf⟩ := lt t tt
    exact ⟨a,s,eμ.symm ▸ am,(ew ▸ qImg s).mpr ⟨n,nw,fn0_function_l K sf⟩,as0⟩
  obtain ⟨L₀,eL,lCode0⟩ := label_rel_decode Z W e hw₀ oμ₀ qs lsub (ew.symm ▸ ecl.symm ▸ lCode)
  obtain ⟨p₀,ep,ps₀⟩ := single_down Z W e (epr.symm ▸ ps)
  have ord₀ i A (iA : Rd_entry_d i A H₀) a (aa : N.mem a A) : N.IsOrdinal a :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr
      (ord (e.map i) (e.map A) (eq ▸ (bool_entry_image Z W e).mp iA) (e.map a) (e.mem.mpr aa))
  refine ⟨w₀,μ₀,A₀,E₀,C₀,L₀,p₀,ce₀,cl₀,pr₀,H₀,n₀,?_,ew,eμ,eA,eE,eC,eL,ep⟩
  exact ⟨hw₀,oμ₀,nn₀,⟨hf₀,hd₀,ord₀,tab₀⟩,packet_slots W seq₀ 0, packet_slots W seq₀ 1, packet_slots W seq₀ 2, packet_slots W seq₀ 3, packet_slots W seq₀ 4, packet_slots W seq₀ 5,eCode0,lCode0,pair_typed_down Z W e (eμ.symm ▸ eE.symm ▸ et),label_typed_down Z W e hw₀ (ew.symm ▸ eμ.symm ▸ eL.symm ▸ lt),ps₀⟩

include Z W in
theorem rank_packet_decode (e : FullMap N M) (inner : Im_d e.map)
    {S₀ : N.Domain} {w μ A E C L h δ z O ce cl ch zs co H n bnd : M.Domain}
    (on : M.IsOrdinal n) (obnd : M.IsOrdinal bnd)
    (bd : ∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd)
    (seq : Wt_seq_d I (fun i : Fin 9=>[μ,A,C,ce,cl,ch,δ,zs,co].get i) H)
    (packet : RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n (e.map S₀)) :
    ∃ w₀ μ₀ A₀ E₀ C₀ L₀ h₀ δ₀ z₀ O₀ ce₀ cl₀ ch₀ zs₀ co₀ H₀ n₀ : N.Domain,
      RankPacket W w₀ μ₀ A₀ E₀ C₀ L₀ h₀ δ₀ z₀ O₀ ce₀ cl₀ ch₀ zs₀ co₀ H₀ n₀ S₀ ∧
      e.map w₀=w ∧ e.map μ₀=μ ∧ e.map A₀=A ∧ e.map E₀=E ∧ e.map C₀=C ∧ e.map L₀=L ∧
      e.map h₀=h ∧ e.map δ₀=δ ∧ e.map z₀=z ∧ e.map O₀=O := by
  obtain ⟨hw,oμ,nn,⟨hf,hd,ord,tab⟩,s0,s1,s2,s3,s4,s5,s6,s7,s8,eCode,lCode,hCode,oCode,et,lt,ht,ot,zs0⟩ := packet
  obtain ⟨H₀,n₀,rows₀,nn₀,hd',hf₀,hd₀,seq₀,tab₀,eq,hr⟩ :=
    ordinal_finite_table_decode Z W e inner nn on obnd seq hf hd bd tab
  let μ₀ := rows₀ 0
  have eμ : e.map μ₀=μ := hr 0
  let A₀ := rows₀ 1
  have eA : e.map A₀=A := hr 1
  let C₀ := rows₀ 2
  have eC : e.map C₀=C := hr 2
  let ce₀ := rows₀ 3
  have ece : e.map ce₀=ce := hr 3
  let cl₀ := rows₀ 4
  have ecl : e.map cl₀=cl := hr 4
  let ch₀ := rows₀ 5
  have ech : e.map ch₀=ch := hr 5
  let δ₀ := rows₀ 6
  have eδ : e.map δ₀=δ := hr 6
  let zs₀ := rows₀ 7
  have ezs : e.map zs₀=zs := hr 7
  let co₀ := rows₀ 8
  have eco : e.map co₀=co := hr 8
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  have ew := (image_omega_kp_l e.map e.inj e.full W K hw₀).eq_l Z.1 hw
  have oμ₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (eμ.symm ▸ oμ)
  obtain ⟨E₀,eE,eCode0⟩ := pair_rel_decode Z W e oμ₀ (T:=E) (fun t tt=>by obtain ⟨a,am,b,bm,ab⟩ := et t tt; exact ⟨a,b,eμ.symm ▸ am,eμ.symm ▸ bm,ab⟩) (ece.symm ▸ eCode)
  obtain ⟨Q₀,qs⟩ := ZF.fseq_space_exists_l J W hw₀ w₀
  have qImg := image_fseq_l W Z e.map e.inj e.full hw₀ (ew.symm ▸ hw) qs
  have lsub t (tt : M.mem t L) : ∃ a s, M.mem a (e.map μ₀) ∧ M.mem s (e.map Q₀) ∧ KPair_d M t a s := by
    obtain ⟨a,am,s,as0,n,nw,sf⟩ := lt t tt
    exact ⟨a,s,eμ.symm ▸ am,(ew ▸ qImg s).mpr ⟨n,nw,fn0_function_l K sf⟩,as0⟩
  obtain ⟨L₀,eL,lCode0⟩ := label_rel_decode Z W e hw₀ oμ₀ qs lsub (ew.symm ▸ ecl.symm ▸ lCode)
  obtain ⟨h₀,eh,hCode0⟩ := pair_rel_decode Z W e oμ₀ (T:=h) (fun t tt=>by obtain ⟨a,am,b,bm,ab⟩ := ht t tt; exact ⟨a,b,eμ.symm ▸ am,eμ.symm ▸ bm,ab⟩) (ech.symm ▸ hCode)
  obtain ⟨P₀,pp⟩ := ZF.exists_cartesianProduct W J w₀ w₀
  have ppImg := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pp
  have osub t (tt : M.mem t O) : ∃ s j, M.mem s (e.map Q₀) ∧ M.mem j (e.map P₀) ∧ KPair_d M t s j := by
    obtain ⟨s,j,tj,⟨n,nw,sf⟩,a,aw,b,bw,ab⟩ := ot t tt
    exact ⟨s,j,(ew ▸ qImg s).mpr ⟨n,nw,fn0_function_l K sf⟩,(ew ▸ ppImg j).mpr ⟨a,aw,b,bw,ab⟩,tj⟩
  obtain ⟨O₀,eO,oCode0⟩ := response_rel_decode Z W e hw₀ qs pp osub (ew.symm ▸ eco.symm ▸ oCode)
  obtain ⟨z₀,ez,zs00⟩ := single_down Z W e (ezs.symm ▸ zs0)
  have ord₀ i A (iA : Rd_entry_d i A H₀) a (aa : N.mem a A) : N.IsOrdinal a :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr
      (ord (e.map i) (e.map A) (eq ▸ (bool_entry_image Z W e).mp iA) (e.map a) (e.mem.mpr aa))
  refine ⟨w₀,μ₀,A₀,E₀,C₀,L₀,h₀,δ₀,z₀,O₀,ce₀,cl₀,ch₀,zs₀,co₀,H₀,n₀,?_,ew,eμ,eA,eE,eC,eL,eh,eδ,ez,eO⟩
  exact ⟨hw₀,oμ₀,nn₀,⟨hf₀,hd₀,ord₀,tab₀⟩,packet_slots W seq₀ 0, packet_slots W seq₀ 1, packet_slots W seq₀ 2, packet_slots W seq₀ 3, packet_slots W seq₀ 4, packet_slots W seq₀ 5, packet_slots W seq₀ 6, packet_slots W seq₀ 7, packet_slots W seq₀ 8,eCode0,lCode0,hCode0,oCode0,pair_typed_down Z W e (eμ.symm ▸ eE.symm ▸ et),label_typed_down Z W e hw₀ (ew.symm ▸ eμ.symm ▸ eL.symm ▸ lt),pair_typed_down Z W e (eμ.symm ▸ eh.symm ▸ ht),response_typed_down Z W e hw₀ (ew.symm ▸ eO.symm ▸ ot),zs00⟩

#print axioms root_packet_decode
#print axioms rank_packet_decode
end UltimateL.HODSeat.UBScaleSource
