import UltimateL_WoodinGHLarsonComparePrefixes

/-! Pull both continuous prefixes back before evaluating the
ordinal Boolean comparator. When a non-negative old node had labels,
its old child edges are suppressed even if its substituted labels
are empty. This preserves the old leaf/union precedence exactly. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate GhLarsonPrefixSubEdge / ghLarsonPrefixSubEdge_m (H L F b a) in M :=
  ⟪rd_entry0_sat_l(b,a,H) ∧ (a ∈ L ∨ ¬ ∃ s, rd_entry0_sat_l(a,s,F))⟫

set_predicate GhLarsonPrefixSubLabel / ghLarsonPrefixSubLabel_m (Words C F a u) in M :=
  ⟪∃ s ∈ Words, rd_entry0_sat_l(a,s,F) ∧ GhLarsonPrefixForces(Words,C,u,s)⟫

structure GhLarsonPrefixSubGraph (Words C T H L F H' F' : M.Domain) : Prop where
  edge : ∀ b a, Rd_entry_d b a H' ↔ M.mem b T ∧ M.mem a T ∧ GhLarsonPrefixSubEdge (M:=M) H L F b a
  label : ∀ a u, Rd_entry_d a u F' ↔ M.mem a T ∧ M.mem u Words ∧ GhLarsonPrefixSubLabel (M:=M) Words C F a u

include Z in
theorem gh_larson_prefix_subgraph_exists (Words C T H L F : M.Domain) :
    ∃ H' F', GhLarsonPrefixSubGraph (M:=M) Words C T H L F H' F' := by
  obtainₛ H',_he,hp := ⟪b,a ∈ T | GhLarsonPrefixSubEdge(H,L,F,b,a)⟫ using I
  obtainₛ G,gg := ⟪T ∪ Words⟫
  obtainₛ F',_fe,fp := ⟪a,u ∈ G | a ∈ T ∧ u ∈ Words ∧ GhLarsonPrefixSubLabel(Words,C,F,a,u)⟫ using I
  exact ⟨H',F',hp,fun a u => (fp a u).trans
    ⟨fun h => h.2.2,fun h => ⟨(gg a).mpr (.inl h.1),(gg u).mpr (.inr h.2.1),h⟩⟩⟩

theorem gh_larson_prefix_subgraph_wf {Words C T H L F H' F' : M.Domain}
    (wf : Wf_rel_d T H) (g : GhLarsonPrefixSubGraph (M:=M) Words C T H L F H' F') : Wf_rel_d T H' := by
  intro A sub ne
  obtain ⟨a,aa,an⟩ := wf A sub ne
  exact ⟨a,aa,fun b ba be => an b ba ((g.edge b a).mp be).2.2.1⟩

include Z W in
theorem gh_larson_prefix_forces_full_iff {Words C u s : N.Domain} :
    GhLarsonPrefixForces (M:=N) Words C u s ↔
    GhLarsonPrefixForces (M:=M) (e.map Words) (e.map C) (e.map u) (e.map s) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · intro f p ps
    obtain ⟨p₀,p₀s,rfl⟩ := (e.full s p).mp ps
    obtain ⟨a,aw,b,bw,ab,au,pb⟩ := f p₀ p₀s
    exact ⟨e.map a,e.mem.mpr aw,e.map b,e.mem.mpr bw,(entry a b C).mp ab,
      (image_subset_iff_l e.map e.inj e.full).mpr au,e.mem.mpr pb⟩
  · intro f p ps
    obtain ⟨a,aw,b,bw,ab,au,pb⟩ := f (e.map p) (e.mem.mpr ps)
    obtain ⟨a₀,a₀w,rfl⟩ := (e.full Words a).mp aw
    obtain ⟨b₀,b₀w,rfl⟩ := (e.full Words b).mp bw
    exact ⟨a₀,a₀w,b₀,b₀w,(entry a₀ b₀ C).mpr ab,
      (image_subset_iff_l e.map e.inj e.full).mp au,e.mem.mp pb⟩

include Z W in
theorem gh_larson_prefix_subgraph_full {Words C T H L F H' F' : N.Domain}
    (g : GhLarsonPrefixSubGraph (M:=N) Words C T H L F H' F') :
    GhLarsonPrefixSubGraph (M:=M) (e.map Words) (e.map C) (e.map T) (e.map H)
      (e.map L) (e.map F) (e.map H') (e.map F') := by
  let K₀ := ZF.modelsKP W
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have none a : (¬ ∃ s, Rd_entry_d a s F) ↔ (¬ ∃ s, Rd_entry_d (e.map a) s (e.map F)) := by
    constructor
    · rintro no ⟨s,as'⟩
      obtain ⟨a',s',a's',eq,_⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full F _ _ as'
      exact no ⟨s',e.inj eq ▸ a's'⟩
    · rintro no ⟨s,as'⟩
      exact no ⟨e.map s,(entry a s F).mp as'⟩
  constructor
  · intro b a
    apply Iff.intro
    · intro ba
      obtain ⟨b₀,a₀,b₀a₀,rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full H' _ _ ba
      obtain ⟨bt,at',ba₀,gate⟩ := (g.edge b₀ a₀).mp b₀a₀
      exact ⟨e.mem.mpr bt,e.mem.mpr at',(entry b₀ a₀ H).mp ba₀,
        gate.imp e.mem.mpr (none a₀).mp⟩
    · rintro ⟨bt,at',ba,gate⟩
      obtain ⟨b₀,b₀t,rfl⟩ := (e.full T b).mp bt
      obtain ⟨a₀,a₀t,rfl⟩ := (e.full T a).mp at'
      exact (entry b₀ a₀ H').mp ((g.edge b₀ a₀).mpr
        ⟨b₀t,a₀t,(entry b₀ a₀ H).mpr ba,gate.imp e.mem.mp (none a₀).mpr⟩)
  · intro a u
    apply Iff.intro
    · intro au
      obtain ⟨a₀,u₀,a₀u₀,rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full F' _ _ au
      obtain ⟨at',uw,s,sw,as',force⟩ := (g.label a₀ u₀).mp a₀u₀
      exact ⟨e.mem.mpr at',e.mem.mpr uw,e.map s,e.mem.mpr sw,(entry a₀ s F).mp as',
        (gh_larson_prefix_forces_full_iff Z W e).mp force⟩
    · rintro ⟨at',uw,s,sw,as',force⟩
      obtain ⟨a₀,a₀t,rfl⟩ := (e.full T a).mp at'
      obtain ⟨u₀,u₀w,rfl⟩ := (e.full Words u).mp uw
      obtain ⟨s₀,s₀w,rfl⟩ := (e.full Words s).mp sw
      exact (entry a₀ u₀ F').mp ((g.label a₀ u₀).mpr
        ⟨a₀t,u₀w,s₀,s₀w,(entry a₀ s₀ F).mpr as',(gh_larson_prefix_forces_full_iff Z W e).mpr force⟩)

set_option maxHeartbeats 2300000 in
theorem gh_larson_prefix_subgraph_truth {w Words C x y T H L F H' F' V V' : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w w Words)
    (xf : M.IsSetFunctionFromTo I x w w) (out : GhPrefixOutput (M:=M) Words C x y)
    (wf : Wf_rel_d T H)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s Words)
    (g : GhLarsonPrefixSubGraph (M:=M) Words C T H L F H' F')
    (ev : Bsem_d I T H L F y V) (ev' : Bsem_d I T H' L F' x V') :
    ∀ a, M.mem a T → (M.mem a V' ↔ M.mem a V) := by
  obtainₛ D,dd := ⟪a ∈ T | ¬ (a ∈ V' ↔ a ∈ V)⟫
  intro a at'
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,ad,min⟩ := wf D (fun t td => ((dd t).mp td).1) ⟨a,(dd a).mpr ⟨at',fail⟩⟩
  obtain ⟨at',bad⟩ := (dd a).mp ad
  have below b (bt : M.mem b T) (ba : Rd_entry_d b a H) : M.mem b V' ↔ M.mem b V := by
    apply Classical.byContradiction
    intro fail
    exact min b ((dd b).mpr ⟨bt,fail⟩) ba
  have leaf : Blit_d I F' x a ↔ Blit_d I F y a := by
    constructor
    · rintro ⟨u,au,ux⟩
      obtain ⟨_,uw,s,sw,as',us⟩ := (g.label a u).mp au
      exact ⟨s,as',(gh_larson_prefix_forces_iff Z hw fs xf sw out).mpr ⟨u,uw,ux,us⟩⟩
    · rintro ⟨s,as',sy⟩
      have sw := labels a s at' as'
      obtain ⟨u,uw,ux,us⟩ := (gh_larson_prefix_forces_iff Z hw fs xf sw out).mp sy
      exact ⟨u,(g.label a u).mpr ⟨at',uw,s,sw,as',us⟩,ux⟩
  have child : (M.mem a L ∨ ¬∃ s, Rd_entry_d a s F) →
      ((∃ b, M.mem b T ∧ Rd_entry_d b a H' ∧ M.mem b V') ↔
        ∃ b, M.mem b T ∧ Rd_entry_d b a H ∧ M.mem b V) := by
    intro gate
    constructor
    · rintro ⟨b,bt,ba,bv⟩
      have ba' := ((g.edge b a).mp ba).2.2.1
      exact ⟨b,bt,ba',(below b bt ba').mp bv⟩
    · rintro ⟨b,bt,ba,bv⟩
      exact ⟨b,bt,(g.edge b a).mpr ⟨bt,at',ba,gate⟩,(below b bt ba).mpr bv⟩
  apply bad
  refine (bsem_node_l I ev' at').trans (?_ : _ ↔ _)
  rw [bsem_node_l I ev at']
  refine or_congr leaf ?_
  by_cases an : M.mem a L
  · simp only [an,true_and,Buni_d,not_true_eq_false,false_and,or_false]
    exact not_congr (child (.inl an))
  · by_cases no : ¬ ∃ s, Rd_entry_d a s F
    · have no' : ¬ ∃ s, Rd_entry_d a s F' := by
        rintro ⟨u,au⟩
        obtain ⟨_,_,s,_,as',_⟩ := (g.label a u).mp au
        exact no ⟨s,as'⟩
      simp only [an,false_and,false_or,Buni_d,not_false_eq_true,true_and]
      exact ⟨fun h => ⟨no,(child (.inr no)).mp h.2⟩,fun h => ⟨no',(child (.inr no)).mpr h.2⟩⟩
    · have blocked : ¬ ∃ b, M.mem b T ∧ Rd_entry_d b a H' ∧ M.mem b V' := by
        rintro ⟨b,_,ba,_⟩
        exact (((g.edge b a).mp ba).2.2.2.elim an no)
      have oldNo : ¬ Buni_d I L F a := fun b => no b.2
      simp only [an,false_and,false_or,oldNo,blocked,and_false]

#print axioms gh_larson_prefix_subgraph_full
#print axioms gh_larson_prefix_subgraph_truth
end UltimateL.Intro.RankMarker
