import UBOrdinalPacketSyntax
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem pair_typed_total {μ T : M.Domain} (oμ : M.IsOrdinal μ) (ty : PairTyped μ T) :
    ∀ t, M.mem t T → ∃ c, PairRecord Z t c := by
  intro t tt
  obtain ⟨a,am,b,bm,ab⟩ := ty t tt
  obtain ⟨c,_,code⟩ := pair_record_exists Z (oμ.mem am) (oμ.mem bm) ab
  exact ⟨c,code⟩
include Z in
theorem label_typed_total {w μ T : M.Domain} (hw : M.IsOmega w) (oμ : M.IsOrdinal μ) (ty : LabelTyped w μ T) :
    ∀ t, M.mem t T → ∃ c, LabelRecord Z w t c := by
  intro t tt
  obtain ⟨a,am,s,ab,n,nw,sf⟩ := ty t tt
  obtain ⟨c,_,code⟩ := label_record_exists Z hw (oμ.mem am) nw (fn0_function_l K sf) ab
  exact ⟨c,code⟩
include Z in
theorem response_typed_total {w T : M.Domain} (hw : M.IsOmega w) (ty : ResponseTyped w T) :
    ∀ t, M.mem t T → ∃ c, ResponseRecord Z w t c := by
  intro t tt
  obtain ⟨s,j,tj,⟨n,nw,sf⟩,a,aw,b,bw,ab⟩ := ty t tt
  obtain ⟨c,_,code⟩ := response_record_exists Z hw nw (fn0_function_l K sf)
    ((hw.isOrdinal K).mem aw) ((hw.isOrdinal K).mem bw) tj ab
  exact ⟨c,code⟩

include Z in
theorem record_code_eq {T T' C : M.Domain} {record : M.Domain → M.Domain → Prop}
    (p : ∀ c, M.mem c C ↔ ∃ t, M.mem t T ∧ record t c)
    (q : ∀ c, M.mem c C ↔ ∃ t, M.mem t T' ∧ record t c)
    (tp : ∀ t, M.mem t T → ∃ c, record t c)
    (tq : ∀ t, M.mem t T' → ∃ c, record t c)
    (inj : ∀ t t' c, record t c → record t' c → t=t') : T=T' := by
  refine Z.1.eq_of_same_members _ _ fun t=>⟨?_,?_⟩
  · intro tt
    obtain ⟨c,tc⟩ := tp t tt
    obtain ⟨t',tt',tc'⟩ := (q c).mp ((p c).mpr ⟨t,tt,tc⟩)
    exact (inj t' t c tc' tc) ▸ tt'
  · intro tt
    obtain ⟨c,tc⟩ := tq t tt
    obtain ⟨t',tt',tc'⟩ := (p c).mp ((q c).mpr ⟨t,tt,tc⟩)
    exact (inj t' t c tc' tc) ▸ tt'

include Z in
theorem packet_slot_unique {H A B : M.Domain} (k : Nat) (hf : M.IsSetFunction I H)
    (p : ∃ i, Num_d k i ∧ Rd_entry_d i A H)
    (q : ∃ i, Num_d k i ∧ Rd_entry_d i B H) : A=B := by
  obtain ⟨i,ni,ia⟩ := p
  obtain ⟨j,nj,jb⟩ := q
  have eq := num_unique_l Z.1 ni nj
  exact hf.2 i A B ia (eq.symm ▸ jb)

include Z in
theorem packet_slots {k : Nat} {v : Fin k → M.Domain} {H : M.Domain}
    (h : Wt_seq_d I v H) (i : Fin k) : ∃ j, Num_d i.val j ∧ Rd_entry_d j (v i) H := by
  obtain ⟨j,nj⟩ := num_exists_l K i.val
  exact ⟨j,nj,(h.entries j (v i)).mpr ⟨i,nj,rfl⟩⟩

-- Root and rank packet read uniqueness use the literal code, not a
-- chosen preferred representation.
include Z in
theorem root_packet_unique {S w μ A E C L p ce cl pr H n w' μ' A' E' C' L' p' ce' cl' pr' H' n' : M.Domain}
    (a : RootPacket Z w μ A E C L p ce cl pr H n S)
    (b : RootPacket Z w' μ' A' E' C' L' p' ce' cl' pr' H' n' S) :
    w=w' ∧ μ=μ' ∧ A=A' ∧ E=E' ∧ C=C' ∧ L=L' ∧ p=p' := by
  obtain ⟨hw,oμ,nn,⟨hf,hd,ord,tab⟩,s0,s1,s2,s3,s4,s5,eC,lC,et,lt,root⟩ := a
  obtain ⟨hw',oμ',nn',⟨hf',hd',ord',tab'⟩,s0',s1',s2',s3',s4',s5',eC',lC',et',lt',root'⟩ := b
  have ew := hw.eq_l Z.1 hw'
  subst w'
  have en := num_unique_l Z.1 nn nn'
  subst n'
  have on := (hw.isOrdinal K).mem (num_mem_l Z.1 hw nn)
  have eh := ordinal_table_unique Z on hf hd hf' hd' ord ord' tab tab'
  subst H'
  have eμ := packet_slot_unique Z 0 hf s0 s0'
  have eA := packet_slot_unique Z 1 hf s1 s1'
  have eC0 := packet_slot_unique Z 2 hf s2 s2'
  have eeC := packet_slot_unique Z 3 hf s3 s3'
  have elC := packet_slot_unique Z 4 hf s4 s4'
  have epr := packet_slot_unique Z 5 hf s5 s5'
  subst μ' A' C' ce' cl' pr'
  have eE := record_code_eq Z eC eC' (pair_typed_total Z oμ et) (pair_typed_total Z oμ et') (fun _ _ _=>pair_record_inj Z)
  have eL := record_code_eq Z lC lC' (label_typed_total Z hw oμ lt) (label_typed_total Z hw oμ lt') (fun _ _ _=>label_record_inj Z hw)
  have ep := (root' p).mp ((root p).mpr rfl)
  exact ⟨rfl,rfl,rfl,eE,rfl,eL,ep⟩

include Z in
theorem rank_packet_unique {S w μ A E C L h δ z O ce cl ch zs co H n
    w' μ' A' E' C' L' h' δ' z' O' ce' cl' ch' zs' co' H' n' : M.Domain}
    (a : RankPacket Z w μ A E C L h δ z O ce cl ch zs co H n S)
    (b : RankPacket Z w' μ' A' E' C' L' h' δ' z' O' ce' cl' ch' zs' co' H' n' S) :
    w=w' ∧ μ=μ' ∧ A=A' ∧ E=E' ∧ C=C' ∧ L=L' ∧ h=h' ∧ δ=δ' ∧ z=z' ∧ O=O' := by
  obtain ⟨hw,oμ,nn,⟨hf,hd,ord,tab⟩,s0,s1,s2,s3,s4,s5,s6,s7,s8,eC,lC,hC,oC,et,lt,ht,ot,zs0⟩ := a
  obtain ⟨hw',oμ',nn',⟨hf',hd',ord',tab'⟩,s0',s1',s2',s3',s4',s5',s6',s7',s8',eC',lC',hC',oC',et',lt',ht',ot',zs1⟩ := b
  have ew := hw.eq_l Z.1 hw'; subst w'
  have en := num_unique_l Z.1 nn nn'; subst n'
  have on := (hw.isOrdinal K).mem (num_mem_l Z.1 hw nn)
  have eh := ordinal_table_unique Z on hf hd hf' hd' ord ord' tab tab'; subst H'
  have eμ := packet_slot_unique Z 0 hf s0 s0'
  have eA := packet_slot_unique Z 1 hf s1 s1'
  have eC0 := packet_slot_unique Z 2 hf s2 s2'
  have eeC := packet_slot_unique Z 3 hf s3 s3'
  have elC := packet_slot_unique Z 4 hf s4 s4'
  have ehC := packet_slot_unique Z 5 hf s5 s5'
  have eδ := packet_slot_unique Z 6 hf s6 s6'
  have ezs := packet_slot_unique Z 7 hf s7 s7'
  have eoC := packet_slot_unique Z 8 hf s8 s8'
  subst μ' A' C' ce' cl' ch' δ' zs' co'
  have eE := record_code_eq Z eC eC' (pair_typed_total Z oμ et) (pair_typed_total Z oμ et') (fun _ _ _=>pair_record_inj Z)
  have eL := record_code_eq Z lC lC' (label_typed_total Z hw oμ lt) (label_typed_total Z hw oμ lt') (fun _ _ _=>label_record_inj Z hw)
  have eH := record_code_eq Z hC hC' (pair_typed_total Z oμ ht) (pair_typed_total Z oμ ht') (fun _ _ _=>pair_record_inj Z)
  have eO := record_code_eq Z oC oC' (response_typed_total Z hw ot) (response_typed_total Z hw ot') (fun _ _ _=>response_record_inj Z hw)
  have ez := (zs1 z).mp ((zs0 z).mpr rfl)
  exact ⟨rfl,rfl,rfl,eE,rfl,eL,eH,rfl,ez,eO⟩

#print axioms root_packet_unique
#print axioms rank_packet_unique
end UltimateL.HODSeat.UBScaleSource
