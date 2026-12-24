import UltimateL_WoodinGHInfinitaryRead
import UltimateL_WoodinGHCodedTransfer
import UltimateL_WoodinGHReflectingRanks

/-! Descent of an entire indexed family of Boolean subdiagrams
through a full map with the same reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- The row table as well as the graph is small. -/
structure GhLocalBooleanRow (δ S X H L B q : M.Domain) : Prop where
  graph : GhSmallDiagram (M:=M) δ S X H L B
  table : ∀ t, M.mem t q → ∃ i, M.mem i δ ∧ ∃ u, M.mem u X ∧ KPair_d M t i u
  total : ∀ i, M.mem i δ → ∃ u, M.mem u X ∧ Rd_entry_d i u q
  single : ∀ i u v, Rd_entry_d i u q → Rd_entry_d i v q → u=v

private theorem card {w δ : M.Domain} (od : M.IsOrdinal δ) (wd : M.mem w δ) :
    ∃ ν, M.IsInfiniteCardinal I w ν ∧ M.CardinalLessOrEqual I δ ν ∧ M.MemberSubset ν δ := by
  obtain ⟨ν,h,_⟩ := ZF.ordinalCardinal_existsUnique Z I od
  obtain ⟨p,ip,_⟩ := h.2.symm Z I
  obtain ⟨l,il⟩ := ZF.exists_inclusionInjection Z I (od.transitive.memberSubset wd)
  refine ⟨ν,⟨h.1,ZF.exists_compositionInjection Z I il ip⟩,⟨p,ip⟩,?_⟩
  rcases KP.ordinal_trichotomy_l K h.1.1 od with rfl|lt|lt
  · exact fun _ => id
  · exact od.transitive.memberSubset lt
  · exact (h.1.2 δ lt (h.2.symm Z I)).elim

variable {w R S δ θ : N.Domain}
private theorem recover (th : Theta J R θ) (wd : N.mem w δ) (dt : N.mem δ θ)
    (real : Baire_d I (e.map w) (e.map R)) (ad : AD_d I) {A : N.Domain}
    (size : N.CardinalLessOrEqual J A δ) (Y : M.Domain) (ys : M.MemberSubset Y (e.map A)) :
    ∃ y, e.map y = Y := by
  obtain ⟨f,hf,onto⟩ : ∃ f, N.IsSetFunctionFromTo J f R δ ∧ N.IsSetSurjectiveOnto J f R δ := by
    exact Classical.byContradiction fun no => th.2.2 δ dt ⟨⟨w,wd⟩,no⟩
  have big := KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full hf
  obtain ⟨_,inj⟩ := size
  obtain ⟨P,_,power⟩ := gh_coded_powerset_ad Z (ZF.modelsKP W) e real ad
    ((KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp (th.1.mem dt))
    big.1.2 (Wadge.move_onto W Z e.inj e.full onto) inj
  obtain ⟨y,_,eq⟩ := (e.full P Y).mp ((power Y).mpr ys)
  exact ⟨y,eq⟩

set_option maxHeartbeats 1600000 in
/-- No assumption that the large model's set of nodes, ranks or truth
assignments belongs to the small model. The only labels are finite words. -/
theorem gh_infinitary_local_row (nr : Baire_d J w R) (th : Theta J R θ)
    (wd : N.mem w δ) (dt : N.mem δ θ) (fs : Fseq_space_d J w w S)
    (real : Baire_d I (e.map w) (e.map R)) (ad : AD_d I)
    {κ T G C F U h : M.Domain} (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ)
    (wf : Wf_rel_d T G) (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s (e.map S))
    (nu : GhNarrow Z T G (e.map δ) U) (fh : M.IsSetFunctionFromTo I h (e.map δ) T)
    (inside : ∀ i a, Rd_entry_d i a h → M.mem a U) :
    ∃ X H L B q, GhLocalBooleanRow (M:=N) δ S X H L B q ∧
      ∀ x V, Bsem_d I T G C F (e.map x) V → ∀ i a, Rd_entry_d (e.map i) a h →
        (GhBooleanRowHit W X H L B q x i ↔ M.mem a V) := by
  have od := th.1.mem dt
  obtain ⟨ν,inf,size,small⟩ := card Z ((KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp od)
    (e.mem.mpr wd)
  obtain ⟨D,q,iq,rangeD,un,start,down⟩ := gh_infinitary_names Z ord sub nu real.1 inf size fh inside
  have range' u a (ua : Rd_entry_d u a D) : M.mem u (e.map δ) ∧ M.mem a T :=
    ⟨small u (rangeD u a ua).1,nu.1 a (rangeD u a ua).2⟩
  obtain ⟨X,H,L,B,g,dx,eval⟩ := gh_infinitary_relabel Z (N:=C) wf labels range' un down
  obtain ⟨μ,im,sm,ms⟩ := card W od wd
  have back := ZF.exists_inclusionInjection W J ms
  obtainₛ P,pp := ⟪δ × δ⟫ using J
  obtainₛ Q,pq := ⟪δ × S⟫ using J
  have bp : M.IsCartesianProduct I (e.map P) (e.map δ) (e.map δ) := image_product_l e.map e.inj e.full pp
  have bq : M.IsCartesianProduct I (e.map Q) (e.map δ) (e.map S) := image_product_l e.map e.inj e.full pq
  have lift {Y} (s : N.CardinalLessOrEqual J Y μ) : N.CardinalLessOrEqual J Y δ := by
    obtain ⟨_,a⟩ := s
    obtain ⟨_,b⟩ := back
    exact ZF.exists_compositionInjection W J a b
  have ps := lift (ZF.infinite_product_l J W nr.1 im sm sm pp)
  have qs := lift (ZF.infinite_product_l J W nr.1 im sm (ZF.fseq_bound_l J W nr.1 im im.2 fs) pq)
  have idd : N.CardinalLessOrEqual J δ δ := ZF.exists_inclusionInjection W J (fun _ => id)
  have hs : M.MemberSubset H (e.map P) := by
    intro t ht
    obtain ⟨v,vx,u,ux,pr⟩ := g.edges t ht
    exact (bp t).mpr ⟨v,g.nodes v vx,u,g.nodes u ux,pr⟩
  have bs : M.MemberSubset B (e.map Q) := by
    intro t tb
    obtain ⟨v,vx,s,ss,pr⟩ := g.labels t tb
    exact (bq t).mpr ⟨v,g.nodes v vx,s,ss,pr⟩
  have qt i u (iu : Rd_entry_d i u q) : M.mem u X := by
    obtain ⟨a,_,ia⟩ := fh.2.2 i (iq.1.input_mem_of_pairMember iu)
    exact (dx u).mpr ⟨a,start i u a iu ia⟩
  have qp : M.MemberSubset q (e.map P) := by
    intro t tq
    obtain ⟨i,u,pr⟩ := iq.1.1.1 t tq
    have iu : Rd_entry_d i u q := ⟨t,pr,tq⟩
    exact (bp t).mpr ⟨i,iq.1.input_mem_of_pairMember iu,u,g.nodes u (qt i u iu),pr⟩
  obtain ⟨X',rfl⟩ := recover Z W e th wd dt real ad idd X g.nodes
  obtain ⟨H',rfl⟩ := recover Z W e th wd dt real ad ps H hs
  obtain ⟨L',rfl⟩ := recover Z W e th wd dt real ad idd L (fun a al => g.nodes a (g.neg a al))
  obtain ⟨B',rfl⟩ := recover Z W e th wd dt real ad qs B bs
  obtain ⟨q',rfl⟩ := recover Z W e th wd dt real ad ps q qp
  have native := gh_infinitary_reflect Z W e g
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨X',H',L',B',q',⟨native,?_,?_,?_⟩,?_⟩
  · intro t tq
    have big := e.mem.mpr tq
    obtain ⟨i,u,pr⟩ := iq.1.1.1 _ big
    obtain ⟨j,v,jv,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pr
    have iu : Rd_entry_d (e.map j) (e.map v) (e.map q') := ⟨_,pr,big⟩
    exact ⟨j,e.mem.mp (iq.1.input_mem_of_pairMember iu),v,e.mem.mp (qt _ _ iu),jv⟩
  · intro i hi
    obtain ⟨u,_,iu⟩ := iq.1.2.2 _ (e.mem.mpr hi)
    obtain ⟨v,vx,rfl⟩ := (e.full X' u).mp (qt _ _ iu)
    exact ⟨v,vx,(edge i v q').mpr iu⟩
  · intro i u v iu iv
    exact e.inj (iq.1.1.2 _ _ _ ((edge i u q').mp iu) ((edge i v q').mp iv))
  · intro x V ev i a ia
    obtain ⟨u,_,iu⟩ := iq.1.2.2 _ (fh.input_mem_of_pairMember ia)
    obtain ⟨Y,ey,_⟩ := bsem_exists_unique_l I Z g.wf (e.map L') (e.map B') (e.map x)
    exact (gh_infinitary_hit_iff Z W e native.wf g.wf x i).trans
      ((gh_infinitary_row_hit Z g.wf iq.1 iu ey).trans (eval _ V Y ev ey u a (start _ _ _ iu ia)))

#print axioms gh_infinitary_local_row
end UltimateL.Intro.RankMarker
