import UBOrdinalFiniteTable
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
noncomputable def packet_slot_m (k : Nat) {n : Nat} (H a : Term n) : Formula 1 n :=
  .existsE (.conj (num_m k .newest) (rd_entry0_m .newest a.weaken H.weaken))
@[simp] theorem packet_slot_closed_l (k : Nat) {n : Nat} (H a : Term n)
    (hH : H.freeSupport = []) (ha : a.freeSupport = []) : (packet_slot_m k H a).FreeClosed :=
  ⟨num_closed_l _ _ rfl,rd_entry0_m_freeClosed _ _ _ rfl (by simpa using ha) (by simpa using hH)⟩
theorem packet_slot_sat_l (h : Extensional M) (k : Nat) {n : Nat} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m k H a) ↔ ∃ i, Num_d k i ∧ Rd_entry_d i (a.eval ρ) (H.eval ρ) := by
  simp only [packet_slot_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,num_sat_l,rd_entry0_sat_l h,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
theorem packet_slot0_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 0 H a) ↔ ∃ k, Num_d 0 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 0 ρ H a
theorem packet_slot1_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 1 H a) ↔ ∃ k, Num_d 1 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 1 ρ H a
theorem packet_slot2_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 2 H a) ↔ ∃ k, Num_d 2 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 2 ρ H a
theorem packet_slot3_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 3 H a) ↔ ∃ k, Num_d 3 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 3 ρ H a
theorem packet_slot4_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 4 H a) ↔ ∃ k, Num_d 4 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 4 ρ H a
theorem packet_slot5_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 5 H a) ↔ ∃ k, Num_d 5 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 5 ρ H a
theorem packet_slot6_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 6 H a) ↔ ∃ k, Num_d 6 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 6 ρ H a
theorem packet_slot7_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 7 H a) ↔ ∃ k, Num_d 7 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 7 ρ H a
theorem packet_slot8_l (h : Extensional M) {n} (ρ : Env M n) (H a : Term n) :
    Formula.satisfies ρ (packet_slot_m 8 H a) ↔ ∃ k, Num_d 8 k ∧ Rd_entry_d k (a.eval ρ) (H.eval ρ) :=
  packet_slot_sat_l h 8 ρ H a
theorem packet_num6_l (h : Extensional M) {n} (ρ : Env M n) (N : Term n) :
    Formula.satisfies ρ (num0_m 6 N) ↔ Num_d 6 (N.eval ρ) := num0_sat_l h 6 ρ N
theorem packet_num9_l (h : Extensional M) {n} (ρ : Env M n) (N : Term n) :
    Formula.satisfies ρ (num0_m 9 N) ↔ Num_d 9 (N.eval ρ) := num0_sat_l h 9 ρ N

set_predicate PairTyped / pairTyped_m (μ T) in M :=
  ⟪∀ p ∈ T, ∃ a ∈ μ, ∃ b ∈ μ, kpair0_sat_l(p,a,b)⟫
set_predicate LabelTyped / labelTyped_m (w μ T) in M :=
  ⟪∀ p ∈ T, ∃ a ∈ μ, ∃ s, kpair0_sat_l(p,a,s) ∧ ∃ n ∈ w, Fn0_d(n,w,s)⟫
set_predicate ResponseTyped / responseTyped_m (w T) in M :=
  ⟪∀ p ∈ T, ∃ s j, kpair0_sat_l(p,s,j) ∧ (∃ n ∈ w, Fn0_d(n,w,s)) ∧
      ∃ i ∈ w, ∃ a ∈ w, kpair0_sat_l(j,i,a)⟫
set_predicate TableShell / tableShell_m (H n S) in M using Z, Z.1, I :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ Formula.satisfies_isDomain_iff(n,H) ∧
    (∀ i A, rd_entry0_sat_l(i,A,H) → ∀ a ∈ A, KP.ord0_sat_l(a)) ∧ OrdinalTable(H,S)⟫

set_predicate RootPacket / rootPacket_m (w μ A E C L p ce cl pr H n S) in M using Z, Z.1, K, I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ KP.ord0_sat_l(μ) ∧ packet_num6_l(n) ∧ TableShell(H,n,S) ∧
    packet_slot0_l(H,μ) ∧ packet_slot1_l(H,A) ∧ packet_slot2_l(H,C) ∧ packet_slot3_l(H,ce) ∧ packet_slot4_l(H,cl) ∧ packet_slot5_l(H,pr) ∧ PairRelCode(E,ce) ∧ LabelRelCode(w,L,cl) ∧
    PairTyped(μ,E) ∧ LabelTyped(w,μ,L) ∧ Formula.satisfies_isSingleton_iff(pr,p)⟫
set_predicate RankPacket / rankPacket_m (w μ A E C L h δ z O ce cl ch zs co H n S) in M using Z, Z.1, K, I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ KP.ord0_sat_l(μ) ∧ packet_num9_l(n) ∧ TableShell(H,n,S) ∧
    packet_slot0_l(H,μ) ∧ packet_slot1_l(H,A) ∧ packet_slot2_l(H,C) ∧ packet_slot3_l(H,ce) ∧ packet_slot4_l(H,cl) ∧ packet_slot5_l(H,ch) ∧ packet_slot6_l(H,δ) ∧ packet_slot7_l(H,zs) ∧ packet_slot8_l(H,co) ∧ PairRelCode(E,ce) ∧ LabelRelCode(w,L,cl) ∧
    PairRelCode(h,ch) ∧ ResponseRelCode(w,O,co) ∧
    PairTyped(μ,E) ∧ LabelTyped(w,μ,L) ∧ PairTyped(μ,h) ∧ ResponseTyped(w,O) ∧ Formula.satisfies_isSingleton_iff(zs,z)⟫

set_predicate PackedRootRead / packedRootRead_m (S x) in M using Z, Z.1, K, I :=
  ⟪∃ w μ A E C L p ce cl pr H n, RootPacket(w,μ,A,E,C,L,p,ce,cl,pr,H,n,S) ∧ RootRead(A,E,C,L,p,x)⟫
set_predicate PackedRankRead / packedRankRead_m (S x) in M using Z, Z.1, K, I :=
  ⟪∃ w μ A E C L h δ z O ce cl ch zs co H n,
    RankPacket(w,μ,A,E,C,L,h,δ,z,O,ce,cl,ch,zs,co,H,n,S) ∧ RankPayoffRead(w,A,E,C,L,h,δ,z,O,x)⟫

end UltimateL.HODSeat.UBScaleSource
