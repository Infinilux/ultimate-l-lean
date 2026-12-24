import UltimateL_WoodinGHLarsonBooleanSource

/-! The actual small chart reads correctly even for a generic filter
belonging only to the ambient model. Every point in a selected cell
can be pulled back, whereas the realized real cannot in general. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

variable {w X T H L F C U P Q B τ : N.Domain}

include Z W in
theorem gh_larson_lift_name_iff
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (p i a : M.Domain) :
    GhLarsonNamePair (e.map τ) p i a ↔ GhLarsonDecidesDigit (e.map P) (e.map w) p i a := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  constructor
  · rintro ⟨t,it,pt⟩
    obtain ⟨p',t',pt',rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full τ _ _ pt
    obtain ⟨i',a',it',rfl,rfl⟩ := image_kpair_pull_l K₀ Z.1 e.map e.inj e.full it
    obtain ⟨pp,iw,aw,dec⟩ := (name p' i' a').mp ⟨t',it',pt'⟩
    refine ⟨e.mem.mpr pp,e.mem.mpr iw,e.mem.mpr aw,?_⟩
    intro x xp
    obtain ⟨x',xp',rfl⟩ := (e.full p' x).mp xp
    exact (entry i' a' x').mp (dec x' xp')
  · rintro ⟨pp,iw,aw,dec⟩
    obtain ⟨p',pp',rfl⟩ := (e.full P p).mp pp
    obtain ⟨i',iw',rfl⟩ := (e.full w i).mp iw
    obtain ⟨a',aw',rfl⟩ := (e.full w a).mp aw
    obtain ⟨t,it,pt⟩ := (name p' i' a').mpr ⟨pp',iw',aw',fun x xp =>
      (entry i' a' x).mpr (dec _ (e.mem.mpr xp))⟩
    exact ⟨e.map t,image_kpair_l e.map e.full it,(entry p' t τ).mp pt⟩

include Z W in
theorem gh_larson_lift_set_filter {Y G : M.Domain}
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) :
    GhLarsonSetFilter (e.map X) (e.map P) (e.map Q) (e.map B) Y G := by
  refine ⟨g,?_,?_⟩
  · intro p pp
    obtain ⟨p',pp',rfl⟩ := (e.full P p).mp pp
    obtain ⟨px,x,xp⟩ := gh_larson_partition_forcing_condition W code pp'
    exact ⟨(image_subset_iff_l e.map e.inj e.full).mpr px,_,e.mem.mpr xp⟩
  · intro p q pp qp pq
    obtain ⟨p',_,rfl⟩ := (e.full P p).mp pp
    obtain ⟨q',_,rfl⟩ := (e.full P q).mp qp
    have back := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 p' q' Q).mpr pq
    exact (image_subset_iff_l e.map e.inj e.full).mpr ((code.order p' q').mp back).2.2

include Z W in
private theorem larson_lift_hit_row {Y G : M.Domain}
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (sy : M.MemberSubset (e.map C) Y)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) {Parts : N.Domain}
    (ps : N.mem Parts C) :
    ∃ D p, Rd_entry_d Parts D B ∧ N.mem p D ∧ M.mem (e.map p) G := by
  obtain ⟨D,dd⟩ := (code.rowDomain Parts).mp ps
  obtain ⟨p,pg,pd⟩ := g.2.2.2.2.2 _ (sy _ (e.mem.mpr ps)) _
    ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 Parts D B).mp dd)
  obtain ⟨p',pd',rfl⟩ := (e.full D p).mp pd
  exact ⟨D,p',dd,pd',pg⟩

include Z W in
private theorem larson_lift_decisions {Y G : M.Domain}
    (wf : Wf_rel_d (e.map T) (e.map H))
    (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (sy : M.MemberSubset (e.map C) Y)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) :
    ∀ a, M.mem a (e.map T) →
      GhLarsonNodePositive Z (e.map T) (e.map H) (e.map L) (e.map F) G a ∨
      GhLarsonNodeNegative Z (e.map T) (e.map H) (e.map L) (e.map F) G a := by
  intro a at'
  obtain ⟨a',at'',rfl⟩ := (e.full T a).mp at'
  obtain ⟨Parts,ps,cp⟩ := fam.truth a' at''
  obtain ⟨D,p,pD,pd,pg⟩ := larson_lift_hit_row Z W e code sy g ps
  obtain ⟨_,c,cs,sub⟩ := (((code.row Parts D).mp pD).2 p).mp pd
  rcases ((cp c).mp cs).2 with pos|neg
  · refine .inl ⟨_,pg,fun x xp => ?_⟩
    obtain ⟨x',xp',rfl⟩ := (e.full p x).mp xp
    exact (gh_larson_node_sat_full_iff Z W e wf).mp ((pos x').mp (sub x' xp')).2
  · refine .inr ⟨_,pg,fun x xp sx => ?_⟩
    obtain ⟨x',xp',rfl⟩ := (e.full p x).mp xp
    exact ((neg x').mp (sub x' xp')).2 ((gh_larson_node_sat_full_iff Z W e wf).mpr sx)

include Z W in
private theorem larson_lift_unions {Y G : M.Domain}
    (wf : Wf_rel_d (e.map T) (e.map H))
    (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (sy : M.MemberSubset (e.map C) Y)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) :
    ∀ a, M.mem a (e.map T) → ¬M.mem a (e.map L) → (¬∃ s, Rd_entry_d a s (e.map F)) →
      GhLarsonUnionHit Z (e.map T) (e.map H) (e.map L) (e.map F) G a := by
  intro a at' nl nf
  obtain ⟨a',at'',rfl⟩ := (e.full T a).mp at'
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  obtain ⟨Parts,ps,cp⟩ := fam.union a' at'' (fun l => nl (e.mem.mpr l))
    (fun ⟨s,as'⟩ => nf ⟨_,(entry a' s F).mp as'⟩)
  obtain ⟨D,p,pD,pd,pg⟩ := larson_lift_hit_row Z W e code sy g ps
  obtain ⟨_,c,cs,sub⟩ := (((code.row Parts D).mp pD).2 p).mp pd
  refine ⟨_,pg,?_⟩
  rcases ((cp c).mp cs).2 with no|⟨b,bt,ba,yes⟩
  · refine .inl ?_
    rintro x xp ⟨b,bt,ba,bx⟩
    obtain ⟨x',xp',rfl⟩ := (e.full p x).mp xp
    obtain ⟨b',bt',rfl⟩ := (e.full T b).mp bt
    exact ((no x').mp (sub x' xp')).2 b' bt' ((entry b' a' H).mpr ba)
      ((gh_larson_node_sat_full_iff Z W e wf).mpr bx)
  · refine .inr ⟨_,e.mem.mpr bt,(entry b a' H).mp ba,fun x xp => ?_⟩
    obtain ⟨x',xp',rfl⟩ := (e.full p x).mp xp
    exact (gh_larson_node_sat_full_iff Z W e wf).mp ((yes x').mp (sub x' xp')).2.2.2.1

include Z W in
theorem gh_larson_lifted_name_total {Y G : M.Domain}
    (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (sy : M.MemberSubset (e.map C) Y)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) :
    ∀ i, M.mem i (e.map w) →
      ∃ p a, M.mem p G ∧ GhLarsonNamePair (e.map τ) p i a := by
  intro i iw
  obtain ⟨i',iw',rfl⟩ := (e.full w i).mp iw
  obtain ⟨Parts,ps,dp⟩ := fam.digit i' iw'
  obtain ⟨D,p,pD,pd,pg⟩ := larson_lift_hit_row Z W e code sy g ps
  obtain ⟨a,pa⟩ := (gh_larson_local_digit_row W code name iw' dp pD).mp pd
  obtain ⟨t,it,pt⟩ := pa
  exact ⟨e.map p,e.map a,pg,e.map t,image_kpair_l e.map e.full it,
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 p t τ).mp pt⟩

include Z W in
theorem gh_larson_lifted_generic_value {Y G : M.Domain}
    (realX : ∀ x, M.mem x (e.map X) → Fn0_d (e.map w) (e.map w) x)
    (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (sy : M.MemberSubset (e.map C) Y)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) :
    ∃ x, Fn0_d (e.map w) (e.map w) x ∧ GhLarsonValueOn (e.map w) (e.map τ) G x := by
  let w' := e.map w
  let τ' := e.map τ
  obtainₛ A,aA := ⟪w' × w'⟫ using I
  obtainₛ x,xx := ⟪v ∈ A | ∃ i ∈ w', ∃ a ∈ w',
    kpair0_sat_l(v,i,a) ∧ ∃ p ∈ G, GhLarsonNamePair(τ',p,i,a)⟫ using I

  have val : GhLarsonValueOn w' τ' G x := by
    intro i a
    constructor
    · rintro ⟨v,iv,vx⟩
      obtain ⟨_,j,jw,b,_,jb,p,pg,pa⟩ := (xx v).mp vx
      obtain ⟨rfl,rfl⟩ := I.injective iv jb
      exact ⟨jw,p,pg,pa⟩
    · rintro ⟨iw,p,pg,pa⟩
      have aw := ((gh_larson_lift_name_iff Z W e name ..).mp pa).2.2.1
      obtain ⟨v,iv⟩ := I.total i a
      exact ⟨v,iv,(xx v).mpr ⟨(aA v).mpr ⟨i,iw,a,aw,iv⟩,i,iw,a,aw,iv,p,pg,pa⟩⟩
  have sel := gh_larson_lift_set_filter Z W e code g
  refine ⟨x,⟨fun v vx => (aA v).mp ((xx v).mp vx).1,?_,?_⟩,val⟩
  · intro i iw
    obtain ⟨p,a,pg,pa⟩ := gh_larson_lifted_name_total Z W e fam code name sy g i iw
    exact ⟨a,((gh_larson_lift_name_iff Z W e name ..).mp pa).2.2.1,(val i a).mpr ⟨iw,p,pg,pa⟩⟩
  · intro i _ a _ b _ ia ib
    obtain ⟨_,p,pg,pa⟩ := (val i a).mp ia
    obtain ⟨_,q,qg,qb⟩ := (val i b).mp ib
    obtain ⟨y,yX,yp,yq⟩ := gh_larson_set_filter_point sel pg qg
    exact (fn0_function_l K (realX y yX)).1.2 i a b
      (((gh_larson_lift_name_iff Z W e name ..).mp pa).2.2.2 y yp)
      (((gh_larson_lift_name_iff Z W e name ..).mp qb).2.2.2 y yq)

include Z W in
theorem gh_larson_lifted_generic_sound {δ S r : N.Domain} {R E Y G : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R E (e.map δ) (e.map S) (e.map T)
      (e.map H) (e.map L) (e.map F) (e.map r))
    (real : Baire_d I (e.map w) R)
    (sub : M.MemberSubset (e.map X) R) (small : M.MemberSubset (e.map X) E)
    (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (sy : M.MemberSubset (e.map C) Y)
    (g : GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) Y G) :
    ∃ y, M.mem y E ∧ Fn0_d (e.map w) (e.map w) y ∧ GhLarsonValueOn (e.map w) (e.map τ) G y := by
  have realX x (xx : M.mem x (e.map X)) : Fn0_d (e.map w) (e.map w) x :=
    fn0_of_function_l K ((real.2 x).mp (sub x xx))
  have sel := gh_larson_lift_set_filter Z W e code g
  obtain ⟨y,yf,yv⟩ := gh_larson_lifted_generic_value Z W e realX fam code name sy g
  have decide := larson_lift_decisions Z W e src.graph.wf fam code sy g
  have unions := larson_lift_unions Z W e src.graph.wf fam code sy g
  obtain ⟨V,ev,truth⟩ := gh_larson_boolean_truth_assignment Z real.1 src.words src.graph sel realX yf yv
    (fun p i a _ pa => ((gh_larson_lift_name_iff Z W e name p i a).mp pa).2.2.2) decide unions
  obtain ⟨p,pg⟩ := g.2.2.1
  have px := (sel.condition p (g.1 p pg)).1
  have rootTrue : GhLarsonNodeSat Z (e.map T) (e.map H) (e.map L) (e.map F) (e.map r) y :=
    ⟨V,ev,(truth _).mpr ⟨src.root,p,pg,fun x xp =>
      (src.read x (sub x (px x xp))).mp (small x (px x xp))⟩⟩
  exact ⟨y,(src.read y ((real.2 y).mpr (fn0_function_l K yf))).mpr rootTrue,yf,yv⟩

#print axioms gh_larson_lift_name_iff
#print axioms gh_larson_lifted_generic_sound
end UltimateL.Intro.RankMarker
