import UltimateL_WoodinGHLarsonBooleanNormalize
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage

/-! The canonical finite-tag normalization stays in any full inner
model containing the original data. Canonical ordinal pair and sequence
codes are transported by their actual certificates. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

private theorem larson_pair_code (t a : N.Domain) (ot : N.IsOrdinal t) (oa : N.IsOrdinal a)
    (p : M.Domain) :
    Oc_pair_d I (e.map t) (e.map a) p ↔ ∃ q, Oc_pair_d J t a q ∧ e.map q=p := by
  constructor
  · intro code
    obtain ⟨q,c⟩ := oc_pair_exists_l J W ot oa
    exact ⟨q,c,oc_pair_unique_l I Z (oc_pair_image_l W Z e.map e.inj e.full c) code⟩
  · rintro ⟨q,c,rfl⟩
    exact oc_pair_image_l W Z e.map e.inj e.full c

private theorem larson_pair_fixed {t a p : N.Domain} (ot : N.IsOrdinal t) (oa : N.IsOrdinal a) :
    Oc_pair_d I (e.map t) (e.map a) (e.map p) ↔ Oc_pair_d J t a p := by
  refine (larson_pair_code Z W e t a ot oa (e.map p)).trans ⟨?_,?_⟩
  · rintro ⟨q,c,h⟩
    exact e.inj h ▸ c
  · exact fun c => ⟨p,c,rfl⟩

private theorem larson_lit_code {w S t s : N.Domain} (hw : N.IsOmega w)
    (fs : Fseq_space_d J w w S) (ot : N.IsOrdinal t) (ss : N.mem s S) (p : M.Domain) :
    GhLarsonNormLiteral Z (e.map w) (e.map t) (e.map s) p ↔
      ∃ q, GhLarsonNormLiteral W w t s q ∧ e.map q=p := by
  constructor
  · rintro ⟨d,sd,pd⟩
    obtain ⟨n,nw,sf⟩ := (fs s).mp ss
    obtain ⟨c,sc⟩ := oc_seq_exists_l J W nw
      (show N.IsOrdinalValuedSequence J s n from
        ⟨⟨hw.members_areOrdinals K₀ n nw,sf.1,sf.2.1⟩,
          fun _ _ _ sa => (hw.isOrdinal K₀).mem (sf.output_mem_of_pairMember sa)⟩)
    have eq := oc_seq_unique_l I Z (oc_seq_image_l W Z e.map e.inj e.full hw sc) sd
    rw [← eq] at pd
    obtain ⟨q,tag,he⟩ := (larson_pair_code Z W e t c ot (oc_seq_ordinal_l J W sc) p).mp pd
    exact ⟨q,⟨c,sc,tag⟩,he⟩
  · rintro ⟨q,⟨c,sc,tag⟩,rfl⟩
    exact ⟨e.map c,oc_seq_image_l W Z e.map e.inj e.full hw sc,
      oc_pair_image_l W Z e.map e.inj e.full tag⟩

private theorem larson_lit_fixed {w S t s p : N.Domain} (hw : N.IsOmega w)
    (fs : Fseq_space_d J w w S) (ot : N.IsOrdinal t) (ss : N.mem s S) :
    GhLarsonNormLiteral Z (e.map w) (e.map t) (e.map s) (e.map p) ↔
      GhLarsonNormLiteral W w t s p := by
  refine (larson_lit_code Z W e hw fs ot ss (e.map p)).trans ⟨?_,?_⟩
  · rintro ⟨q,c,h⟩
    exact e.inj h ▸ c
  · exact fun c => ⟨p,c,rfl⟩

variable {w S T H L F t₀ t₁ t₂ t₃ U E A B δ : N.Domain}
    (hw : N.IsOmega w) (fs : Fseq_space_d J w w S)
    (ord : N.IsOrdinal δ) (sub : N.MemberSubset T δ)
    (ot₀ : N.IsOrdinal t₀) (ot₁ : N.IsOrdinal t₁) (ot₂ : N.IsOrdinal t₂) (ot₃ : N.IsOrdinal t₃)
include ord sub ot₀ ot₁ ot₂

private theorem larson_old_fixed {a p : N.Domain} (at' : N.mem a T) :
    GhLarsonNormOld Z (e.map t₀) (e.map t₁) (e.map t₂) (e.map a) (e.map p) ↔
      GhLarsonNormOld W t₀ t₁ t₂ a p :=
  or_congr (larson_pair_fixed Z W e ot₀ (ord.mem (sub a at')))
    (or_congr (larson_pair_fixed Z W e ot₁ (ord.mem (sub a at')))
      (larson_pair_fixed Z W e ot₂ (ord.mem (sub a at'))))

private theorem larson_old_preimage {a : N.Domain} (at' : N.mem a T) {p : M.Domain}
    (h : GhLarsonNormOld Z (e.map t₀) (e.map t₁) (e.map t₂) (e.map a) p) :
    ∃ q, GhLarsonNormOld W t₀ t₁ t₂ a q ∧ e.map q=p := by
  have oa := ord.mem (sub a at')
  rcases h with h|h|h
  · obtain ⟨q,g,he⟩ := (larson_pair_code Z W e t₀ a ot₀ oa p).mp h
    exact ⟨q,.inl g,he⟩
  · obtain ⟨q,g,he⟩ := (larson_pair_code Z W e t₁ a ot₁ oa p).mp h
    exact ⟨q,.inr (.inl g),he⟩
  · obtain ⟨q,g,he⟩ := (larson_pair_code Z W e t₂ a ot₂ oa p).mp h
    exact ⟨q,.inr (.inr g),he⟩

include hw fs ot₃
set_option maxHeartbeats 2000000 in
private theorem larson_edge_fixed {p q : N.Domain} :
    GhLarsonNormEdge Z (e.map w) (e.map S) (e.map T) (e.map H) (e.map L) (e.map F)
      (e.map t₀) (e.map t₁) (e.map t₂) (e.map t₃) (e.map p) (e.map q) ↔
    GhLarsonNormEdge W w S T H L F t₀ t₁ t₂ t₃ p q := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have noLeaf a : (¬∃ s, Rd_entry_d (e.map a) s (e.map F)) ↔ ¬∃ s, Rd_entry_d a s F := by
    constructor
    · rintro no ⟨s,as'⟩
      exact no ⟨_,(entry a s F).mp as'⟩
    · rintro no ⟨s,as'⟩
      obtain ⟨a',s',a's',eq,_⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full F _ _ as'
      exact no ⟨s',e.inj eq ▸ a's'⟩
  have c₀ {a r} (at' : N.mem a T) :
      Oc_pair_d I (e.map t₀) (e.map a) (e.map r) ↔ Oc_pair_d J t₀ a r :=
    larson_pair_fixed Z W e ot₀ (ord.mem (sub a at'))
  have c₁ {a r} (at' : N.mem a T) :
      Oc_pair_d I (e.map t₁) (e.map a) (e.map r) ↔ Oc_pair_d J t₁ a r :=
    larson_pair_fixed Z W e ot₁ (ord.mem (sub a at'))
  have c₂ {a r} (at' : N.mem a T) :
      Oc_pair_d I (e.map t₂) (e.map a) (e.map r) ↔ Oc_pair_d J t₂ a r :=
    larson_pair_fixed Z W e ot₂ (ord.mem (sub a at'))
  have c₃ {s r} (ss : N.mem s S) :
      GhLarsonNormLiteral Z (e.map w) (e.map t₃) (e.map s) (e.map r) ↔
        GhLarsonNormLiteral W w t₃ s r :=
    larson_lit_fixed Z W e hw fs ot₃ ss
  constructor
  · rintro (⟨a,at',s,ss,aq,sp,af⟩|⟨a,at',aq,ap,al⟩|
      ⟨a,at',b,bt,aq,bp,ba,nl,nf⟩|⟨a,at',b,bt,aq,bp,ba⟩|⟨a,at',aq,ap⟩)
    · obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
      obtain ⟨s',s's,rfl⟩ := (e.full S s).mp ss
      exact .inl ⟨a',a't,s',s's,(c₀ a't).mp aq,(c₃ s's).mp sp,(entry a' s' F).mpr af⟩
    · obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
      exact .inr (.inl ⟨a',a't,(c₀ a't).mp aq,(c₂ a't).mp ap,e.mem.mp al⟩)
    · obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
      obtain ⟨b',b't,rfl⟩ := (e.full T b).mp bt
      exact .inr (.inr (.inl ⟨a',a't,b',b't,(c₀ a't).mp aq,(c₀ b't).mp bp,(entry b' a' H).mpr ba,
        fun l => nl (e.mem.mpr l),(noLeaf a').mp nf⟩))
    · obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
      obtain ⟨b',b't,rfl⟩ := (e.full T b).mp bt
      exact .inr (.inr (.inr (.inl ⟨a',a't,b',b't,(c₁ a't).mp aq,(c₀ b't).mp bp,(entry b' a' H).mpr ba⟩)))
    · obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
      exact .inr (.inr (.inr (.inr ⟨a',a't,(c₂ a't).mp aq,(c₁ a't).mp ap⟩)))
  · rintro (⟨a,at',s,ss,aq,sp,af⟩|⟨a,at',aq,ap,al⟩|
      ⟨a,at',b,bt,aq,bp,ba,nl,nf⟩|⟨a,at',b,bt,aq,bp,ba⟩|⟨a,at',aq,ap⟩)
    · exact .inl ⟨_,e.mem.mpr at',_,e.mem.mpr ss,(c₀ at').mpr aq,(c₃ ss).mpr sp,(entry a s F).mp af⟩
    · exact .inr (.inl ⟨_,e.mem.mpr at',(c₀ at').mpr aq,(c₂ at').mpr ap,e.mem.mpr al⟩)
    · exact .inr (.inr (.inl ⟨_,e.mem.mpr at',_,e.mem.mpr bt,(c₀ at').mpr aq,(c₀ bt).mpr bp,(entry b a H).mp ba,
        fun l => nl (e.mem.mp l),(noLeaf a).mpr nf⟩))
    · exact .inr (.inr (.inr (.inl ⟨_,e.mem.mpr at',_,e.mem.mpr bt,(c₁ at').mpr aq,(c₀ bt).mpr bp,(entry b a H).mp ba⟩)))
    · exact .inr (.inr (.inr (.inr ⟨_,e.mem.mpr at',(c₂ at').mpr aq,(c₁ at').mpr ap⟩)))

set_option maxHeartbeats 2500000 in
theorem gh_larson_norm_graph_full_image
    (g : GhLarsonNormGraph W w S T H L F t₀ t₁ t₂ t₃ U E A B) :
    GhLarsonNormGraph Z (e.map w) (e.map S) (e.map T) (e.map H) (e.map L) (e.map F)
      (e.map t₀) (e.map t₁) (e.map t₂) (e.map t₃) (e.map U) (e.map E) (e.map A) (e.map B) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have pull := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p
    constructor
    · intro pu
      obtain ⟨q,qu,rfl⟩ := (e.full U p).mp pu
      rcases (g.nodes q).mp qu with ⟨a,at',aq⟩|⟨s,ss,sq⟩
      · exact .inl ⟨_,e.mem.mpr at',(larson_old_fixed Z W e ord sub ot₀ ot₁ ot₂ at').mpr aq⟩
      · exact .inr ⟨_,e.mem.mpr ss,(larson_lit_fixed Z W e hw fs ot₃ ss).mpr sq⟩
    · rintro (⟨a,at',ap⟩|⟨s,ss,sp⟩)
      · obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
        obtain ⟨q,aq,rfl⟩ := larson_old_preimage Z W e ord sub ot₀ ot₁ ot₂ a't ap
        exact e.mem.mpr ((g.nodes q).mpr (.inl ⟨a',a't,aq⟩))
      · obtain ⟨s',s's,rfl⟩ := (e.full S s).mp ss
        obtain ⟨q,sq,rfl⟩ := (larson_lit_code Z W e hw fs ot₃ s's p).mp sp
        exact e.mem.mpr ((g.nodes q).mpr (.inr ⟨s',s's,sq⟩))
  · intro p q
    constructor
    · intro pq
      obtain ⟨p',q',pq',rfl,rfl⟩ := pull pq
      obtain ⟨pu,qu,ed⟩ := (g.edge p' q').mp pq'
      exact ⟨e.mem.mpr pu,e.mem.mpr qu,(larson_edge_fixed Z W e hw fs ord sub ot₀ ot₁ ot₂ ot₃).mpr ed⟩
    · rintro ⟨pu,qu,ed⟩
      obtain ⟨p',pu',rfl⟩ := (e.full U p).mp pu
      obtain ⟨q',qu',rfl⟩ := (e.full U q).mp qu
      exact (entry p' q' E).mp ((g.edge p' q').mpr ⟨pu',qu',
        (larson_edge_fixed Z W e hw fs ord sub ot₀ ot₁ ot₂ ot₃).mp ed⟩)
  · intro p
    constructor
    · intro pa
      obtain ⟨q,qa,rfl⟩ := (e.full A p).mp pa
      obtain ⟨a,at',aq⟩ := (g.negative q).mp qa
      exact ⟨_,e.mem.mpr at',oc_pair_image_l W Z e.map e.inj e.full aq⟩
    · rintro ⟨a,at',ap⟩
      obtain ⟨a',a't,rfl⟩ := (e.full T a).mp at'
      obtain ⟨q,aq,rfl⟩ := (larson_pair_code Z W e t₂ a' ot₂ (ord.mem (sub a' a't)) p).mp ap
      exact e.mem.mpr ((g.negative q).mpr ⟨a',a't,aq⟩)
  · intro p s
    constructor
    · intro ps
      obtain ⟨p',s',ps',rfl,rfl⟩ := pull ps
      obtain ⟨ss,lit⟩ := (g.literal p' s').mp ps'
      exact ⟨e.mem.mpr ss,(larson_lit_fixed Z W e hw fs ot₃ ss).mpr lit⟩
    · rintro ⟨ss,lit⟩
      obtain ⟨s',s's,rfl⟩ := (e.full S s).mp ss
      obtain ⟨p',lit',rfl⟩ := (larson_lit_code Z W e hw fs ot₃ s's p).mp lit
      exact (entry p' s' B).mp ((g.literal p' s').mpr ⟨s's,lit'⟩)
  · intro p pb
    obtain ⟨q,qb,rfl⟩ := (e.full B p).mp pb
    obtain ⟨a,s,qs⟩ := g.literalPairs q qb
    exact ⟨e.map a,e.map s,image_kpair_l e.map e.full qs⟩

#print axioms gh_larson_norm_graph_full_image

omit hw fs ord sub ot₀ ot₁ ot₂ ot₃ in
include W in
private theorem larson_four_nat {w : N.Domain} (hw : N.IsOmega w) :
    ∃ a b c d, N.mem a w ∧ N.mem b w ∧ N.mem c w ∧ N.mem d w ∧
      GhLarsonDistinctTags (M:=N) a b c d := by
  obtain ⟨a,_,aw⟩ := hw.1.1
  obtain ⟨b,ab,bw⟩ := hw.1.2 a aw
  obtain ⟨c,bc,cw⟩ := hw.1.2 b bw
  obtain ⟨d,cd,dw⟩ := hw.1.2 c cw
  have wo := hw.isOrdinal K₀
  have ac := (wo.mem cw).transitive b bc.predecessor_mem a ab.predecessor_mem
  have bd := (wo.mem dw).transitive c cd.predecessor_mem b bc.predecessor_mem
  have ad := (wo.mem dw).transitive c cd.predecessor_mem a ac
  have ne {i j} (h : N.mem i j) : i≠j := fun p => KP.mem_irrefl_d K₀ i (p.symm ▸ h)
  exact ⟨a,b,c,d,aw,bw,cw,dw,ne ab.predecessor_mem,ne ac,ne ad,ne bc.predecessor_mem,ne bd,
    ne cd.predecessor_mem⟩

omit ot₀ ot₁ ot₂ ot₃ in
set_option maxHeartbeats 2200000 in
/-- Produce the new graph inside the fibre. The resulting Boolean
source is valid and has exactly the same root truth for all ambient
inputs, not just the reals from the fibre. No claim of equality of
the two real powersets is involved. -/
theorem gh_larson_normal_source_in_fibre {r : N.Domain} {R D : M.Domain}
    (wf : Wf_rel_d (e.map T) (e.map H))
    (lab : ∀ a s, M.mem a (e.map T) → Rd_entry_d a s (e.map F) → M.mem s (e.map S))
    (rt : N.mem r T)
    (read : ∀ x, M.mem x R → (M.mem x D ↔
      GhLarsonNodeSat Z (e.map T) (e.map H) (e.map L) (e.map F) (e.map r) x)) :
    ∃ κ U E A B p : N.Domain, GhLarsonBooleanSource Z (e.map w) R D
      (e.map κ) (e.map S) (e.map U) (e.map E) (e.map A) (e.map B) (e.map p) := by
  obtain ⟨a,b,c,d,aw,bw,cw,dw,tags⟩ := larson_four_nat W hw
  have wo := hw.isOrdinal K₀
  obtain ⟨U,E,A,B,κ,κo,ub,g⟩ :=
    gh_larson_norm_graph_exists W hw fs ord sub (wo.mem aw) (wo.mem bw) (wo.mem cw) (wo.mem dw)
  obtain ⟨p,rp⟩ := oc_pair_exists_l J W (wo.mem aw) (ord.mem (sub r rt))
  have wide := gh_larson_norm_graph_full_image Z W e hw fs ord sub
    (wo.mem aw) (wo.mem bw) (wo.mem cw) (wo.mem dw) g
  have liftOrd {j : N.Domain} (oj : N.IsOrdinal j) : M.IsOrdinal (e.map j) :=
    (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp oj
  have tags' : GhLarsonDistinctTags (M:=M) (e.map a) (e.map b) (e.map c) (e.map d) :=
    ⟨fun h => tags.ne01 (e.inj h),fun h => tags.ne02 (e.inj h),fun h => tags.ne03 (e.inj h),
      fun h => tags.ne12 (e.inj h),fun h => tags.ne13 (e.inj h),fun h => tags.ne23 (e.inj h)⟩
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have sub' := (image_subset_iff_l e.map e.inj e.full).mpr sub
  have ac := liftOrd (wo.mem aw)
  have bc := liftOrd (wo.mem bw)
  have cc := liftOrd (wo.mem cw)
  have dc := liftOrd (wo.mem dw)
  have cyl := gh_larson_norm_cylinder Z wide tags' hw' (liftOrd ord) sub' bc wf
  have pup := oc_pair_image_l W Z e.map e.inj e.full rp
  have rt' := e.mem.mpr rt
  have pu := (wide.nodes _).mpr (.inl ⟨_,rt',.inl pup⟩)
  refine ⟨κ,U,E,A,B,p,liftOrd κo,(image_subset_iff_l e.map e.inj e.full).mpr ub,fs',cyl,pu,?_⟩
  intro x xr
  refine (read x xr).trans ⟨?_,?_⟩
  · rintro ⟨V,ev,rv⟩
    obtain ⟨V',ev',_⟩ := bsem_exists_unique_l I Z cyl.wf (e.map A) (e.map B) x
    exact ⟨V',ev',(gh_larson_normal_truth Z wide tags' hw' fs' (liftOrd ord)
      sub' ac bc cc dc wf lab ev ev' _ rt' _ pup).mpr rv⟩
  · rintro ⟨V',ev',pv⟩
    obtain ⟨V,ev,_⟩ := bsem_exists_unique_l I Z wf (e.map L) (e.map F) x
    exact ⟨V,ev,(gh_larson_normal_truth Z wide tags' hw' fs' (liftOrd ord)
      sub' ac bc cc dc wf lab ev ev' _ rt' _ pup).mp pv⟩

#print axioms gh_larson_normal_source_in_fibre

end UltimateL.Intro.RankMarker
