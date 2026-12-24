import UltimateL_WoodinGHLarsonCompareCircuitWF

/-! The ambient comparison circuit is exactly the grid computed in
the common model. No unsupported absolute truth of a whole class is
used: the individual wire names and bounded rows are read through
the full map. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W

theorem gh_larson_cmp_address_full_pull {B δ : N.Domain}
    (bo : N.IsOrdinal B) (od : N.IsOrdinal δ)
    {k a b p : M.Domain} (kb : M.mem k (e.map B)) (ad : M.mem a (e.map δ)) (bd : M.mem b (e.map δ))
    (h : GhLarsonCmpAddress Z k a b p) :
    ∃ k₀ a₀ b₀ p₀ : N.Domain, N.mem k₀ B ∧ N.mem a₀ δ ∧ N.mem b₀ δ ∧
      GhLarsonCmpAddress W k₀ a₀ b₀ p₀ ∧
      e.map k₀=k ∧ e.map a₀=a ∧ e.map b₀=b ∧ e.map p₀=p := by
  obtain ⟨k₀,k₀b,rfl⟩ := (e.full B k).mp kb
  obtain ⟨a₀,a₀d,rfl⟩ := (e.full δ a).mp ad
  obtain ⟨b₀,b₀d,rfl⟩ := (e.full δ b).mp bd
  obtain ⟨p₀,code⟩ := gh_larson_cmp_address_exists W (bo.mem k₀b) (od.mem a₀d) (od.mem b₀d)
  exact ⟨k₀,a₀,b₀,p₀,k₀b,a₀d,b₀d,code,rfl,rfl,rfl,
    gh_larson_cmp_address_unique Z (gh_larson_cmp_address_full_push Z W e code) h⟩

include Z W in
theorem gh_larson_cmp_wire_full_iff {t : Env N 8} {w δ H₀ H₁ Q k a b l c d : N.Domain} :
    GhLarsonCmpWire (M:=N) t w δ H₀ H₁ Q k a b l c d ↔
    GhLarsonCmpWire (M:=M) (image_env_l e.map t) (e.map w) (e.map δ)
      (e.map H₀) (e.map H₁) (e.map Q) (e.map k) (e.map a) (e.map b) (e.map l) (e.map c) (e.map d) := by
  have entry (i x F : N.Domain) :
      Rd_entry_d (e.map i) (e.map x) (e.map F) ↔ Rd_entry_d i x F :=
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 i x F).symm
  have eq (i j : N.Domain) : e.map i=e.map j ↔ i=j :=
    ⟨fun h => e.inj h,congrArg e.map⟩
  have mem (i j : N.Domain) : M.mem (e.map i) (e.map j) ↔ N.mem i j := e.mem
  have rows (A : N.Domain) : (∃ i, M.mem i (e.map A) ∧ Rd_entry_d i (e.map b) (e.map Q)) ↔
      ∃ i, N.mem i A ∧ Rd_entry_d i b Q :=
    ⟨fun ⟨i,ia,ib⟩ => by
      obtain ⟨j,ja,rfl⟩ := (e.full A i).mp ia
      exact ⟨j,ja,(entry j b Q).mp ib⟩,
      fun ⟨i,ia,ib⟩ => ⟨e.map i,e.mem.mpr ia,(entry i b Q).mpr ib⟩⟩
  simp only [GhLarsonCmpWire,GhLarsonCmpEq,image_env_l,eq,mem,entry,rows]

theorem gh_larson_cmp_negative_full_iff {t : Env N 8} {L k b : N.Domain} :
    GhLarsonCmpNegative (M:=N) t L k b ↔
    GhLarsonCmpNegative (M:=M) (image_env_l e.map t) (e.map L) (e.map k) (e.map b) := by
  have eq (i j : N.Domain) : e.map i=e.map j ↔ i=j := ⟨fun h => e.inj h,congrArg e.map⟩
  have mem (i j : N.Domain) : M.mem (e.map i) (e.map j) ↔ N.mem i j := e.mem
  simp only [GhLarsonCmpNegative,GhLarsonCmpEq,image_env_l,eq,mem]

include Z W in
theorem gh_larson_cmp_label_full_iff {t : Env N 8} {F₀ F₁ k a b u : N.Domain} :
    GhLarsonCmpLabel (M:=N) t F₀ F₁ k a b u ↔
    GhLarsonCmpLabel (M:=M) (image_env_l e.map t) (e.map F₀) (e.map F₁)
      (e.map k) (e.map a) (e.map b) (e.map u) := by
  have entry (i x F : N.Domain) :
      Rd_entry_d (e.map i) (e.map x) (e.map F) ↔ Rd_entry_d i x F :=
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 i x F).symm
  have eq (i j : N.Domain) : e.map i=e.map j ↔ i=j := ⟨fun h => e.inj h,congrArg e.map⟩
  simp only [GhLarsonCmpLabel,GhLarsonCmpEq,image_env_l,eq,entry]

set_option maxHeartbeats 3000000 in
theorem gh_larson_cmp_circuit_full
    {t : Env N 8} {w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F' : N.Domain}
    (bo : N.IsOrdinal B) (od : N.IsOrdinal δ)
    (g : GhLarsonCmpCircuit W t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F') :
    GhLarsonCmpCircuit Z (image_env_l e.map t) (e.map w) (e.map B) (e.map δ) (e.map Words) (e.map Q)
      (e.map H₀) (e.map H₁) (e.map L) (e.map F₀) (e.map F₁) (e.map X) (e.map H) (e.map L') (e.map F') := by
  have entry i x F := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 i x F
  refine ⟨gh_larson_cmp_grid_full Z W e bo od g.grid,?_,?_,?_⟩
  · intro p q
    constructor
    · intro pq
      obtain ⟨p₀,q₀,pq₀,rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full H _ _ pq
      obtain ⟨k,kb,a,ad,b,bd,l,lb,c,cd,d,dd,pab,qcd,wire⟩ := (g.edges p₀ q₀).mp pq₀
      exact ⟨e.map k,e.mem.mpr kb,e.map a,e.mem.mpr ad,e.map b,e.mem.mpr bd,
        e.map l,e.mem.mpr lb,e.map c,e.mem.mpr cd,e.map d,e.mem.mpr dd,
        gh_larson_cmp_address_full_push Z W e pab,gh_larson_cmp_address_full_push Z W e qcd,
        (gh_larson_cmp_wire_full_iff Z W e).mp wire⟩
    · rintro ⟨k,kb,a,ad,b,bd,l,lb,c,cd,d,dd,pab,qcd,wire⟩
      obtain ⟨k₀,a₀,b₀,p₀,k₀b,a₀d,b₀d,pab₀,rfl,rfl,rfl,rfl⟩ :=
        gh_larson_cmp_address_full_pull Z W e bo od kb ad bd pab
      obtain ⟨l₀,c₀,d₀,q₀,l₀b,c₀d,d₀d,qcd₀,rfl,rfl,rfl,rfl⟩ :=
        gh_larson_cmp_address_full_pull Z W e bo od lb cd dd qcd
      exact (entry p₀ q₀ H).mp ((g.edges p₀ q₀).mpr
        ⟨k₀,k₀b,a₀,a₀d,b₀,b₀d,l₀,l₀b,c₀,c₀d,d₀,d₀d,pab₀,qcd₀,
          (gh_larson_cmp_wire_full_iff Z W e).mpr wire⟩)
  · intro p
    constructor
    · intro pn
      obtain ⟨p₀,p₀n,rfl⟩ := (e.full L' p).mp pn
      obtain ⟨k,kb,a,ad,b,bd,pab,ng⟩ := (g.negative p₀).mp p₀n
      exact ⟨e.map k,e.mem.mpr kb,e.map a,e.mem.mpr ad,e.map b,e.mem.mpr bd,
        gh_larson_cmp_address_full_push Z W e pab,(gh_larson_cmp_negative_full_iff e).mp ng⟩
    · rintro ⟨k,kb,a,ad,b,bd,pab,ng⟩
      obtain ⟨k₀,a₀,b₀,p₀,k₀b,a₀d,b₀d,pab₀,rfl,rfl,rfl,rfl⟩ :=
        gh_larson_cmp_address_full_pull Z W e bo od kb ad bd pab
      exact e.mem.mpr ((g.negative p₀).mpr ⟨k₀,k₀b,a₀,a₀d,b₀,b₀d,pab₀,
        (gh_larson_cmp_negative_full_iff e).mpr ng⟩)
  · intro p u
    constructor
    · intro pu
      obtain ⟨p₀,u₀,pu₀,rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full F' _ _ pu
      obtain ⟨uw,k,kb,a,ad,b,bd,pab,tag⟩ := (g.labels p₀ u₀).mp pu₀
      exact ⟨e.mem.mpr uw,e.map k,e.mem.mpr kb,e.map a,e.mem.mpr ad,e.map b,e.mem.mpr bd,
        gh_larson_cmp_address_full_push Z W e pab,(gh_larson_cmp_label_full_iff Z W e).mp tag⟩
    · rintro ⟨uw,k,kb,a,ad,b,bd,pab,tag⟩
      obtain ⟨u₀,u₀w,rfl⟩ := (e.full Words u).mp uw
      obtain ⟨k₀,a₀,b₀,p₀,k₀b,a₀d,b₀d,pab₀,rfl,rfl,rfl,rfl⟩ :=
        gh_larson_cmp_address_full_pull Z W e bo od kb ad bd pab
      exact (entry p₀ u₀ F').mp ((g.labels p₀ u₀).mpr ⟨u₀w,k₀,k₀b,a₀,a₀d,b₀,b₀d,pab₀,
        (gh_larson_cmp_label_full_iff Z W e).mpr tag⟩)

#print axioms gh_larson_cmp_circuit_full
end UltimateL.Intro.RankMarker
