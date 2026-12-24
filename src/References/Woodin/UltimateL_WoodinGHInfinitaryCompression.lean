import UltimateL_WoodinGHInfinitaryCompare
import UltimateL_WoodinGHInfinitaryWadgePull

/-! Compression for an arbitrary well-founded ordinal-addressed Boolean
diagram. The result in the smaller model has no original diagram,
real norm, payoff or continuous function graph among its read parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- Both read operations are absolute through further full maps that
contain the code. The second one uses two tables on finite words. -/
def GhCompressedBoolean (w R S θ A : M.Domain) : Prop :=
  ∃ δ X H L B q, M.mem w δ ∧ M.mem δ θ ∧ GhLocalBooleanRow (M:=M) δ S X H L B q ∧
    ((∀ x, M.mem x R → (M.mem x A ↔ GhBooleanRowHit Z X H L B q x w)) ∨
     ∃ C D, GhPrefixTable (M:=M) S C ∧ GhPrefixTable (M:=M) S D ∧
       ∀ x, M.mem x R → (M.mem x A ↔ GhPrefixLess Z w δ S X H L B q C D x))

private theorem reduce_row {w R S A D μ δ X H L B q : M.Domain}
    (real : Baire_d I w R) (fs : Fseq_space_d I w w S) (ad : AD_d I)
    (ar : M.MemberSubset A R) (neg : Cm_d R A D)
    (bound : ∀ α, GhClosedRankBelow Z R S D α → M.MemberSubset α μ)
    (od : M.IsOrdinal δ) (wd : M.mem w δ) (large : M.mem μ δ)
    (hits : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z X H L B q x i) :
    ∃ C E, GhPrefixTable (M:=M) S C ∧ GhPrefixTable (M:=M) S E ∧
      ∀ x, M.mem x R → (M.mem x A ↔ GhPrefixLess Z w δ S X H L B q C E x) := by
  obtain ⟨f,fn,onto,law⟩ := gh_infinitary_row_norm Z od wd hits
  obtainₛ P,cp := ⟪u ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,u,x,y) ∧ Below(f,x,y)⟫
  have pack : GhPackedOrdinalRank Z w R f P := by
    refine ⟨fun u up => ((cp u).mp up).1,?_⟩
    intro u x y ur xr yr split
    constructor
    · intro up
      obtain ⟨_,a,_,b,_,s,lt⟩ := (cp u).mp up
      obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split s
      exact lt
    · exact fun lt => (cp u).mpr ⟨ur,x,xr,y,yr,split,lt⟩
  have no : ¬ Reduces (M:=M) w R P D := by
    intro red
    have small := bound δ (gh_packed_rank_reduction_closed Z real fs od fn onto pack red)
    exact KP.mem_irrefl_d K μ (small μ large)
  have red := ((unary_wadge_semilinearity_of_ad Z real ad) D P A
    (fun x xd => ((neg x).mp xd).1) pack.1 (cm_symm_l ar neg)).resolve_left no
  exact gh_infinitary_compare Z real fs law pack.2 red

set_option maxHeartbeats 2000000 in
/-- In the same-real situation the height δ depends only on the original
inner payoff, not on the size or shape of the ambient code. The hypotheses
below require an actual Boolean diagram, not merely a projection tree. -/
theorem gh_infinitary_uniform_compression {w R S θ A : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (th : Theta J R θ)
    (fs : Fseq_space_d J w w S) (real : Baire_d I (e.map w) (e.map R)) (ad : AD_d I)
    (ar : N.MemberSubset A R) :
    ∃ δ, N.mem w δ ∧ N.mem δ θ ∧ ∀ κ T E C F root : M.Domain,
      M.IsOrdinal κ → M.MemberSubset T κ → Wf_rel_d T E → M.mem root T →
      (∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s (e.map S)) →
      (∀ x, M.mem x (e.map R) → ∀ V, Bsem_d I T E C F x V → (M.mem x (e.map A) ↔ M.mem root V)) →
      ∃ X H L B q, GhLocalBooleanRow (M:=N) δ S X H L B q ∧
        ((∀ x, N.mem x R → (N.mem x A ↔ GhBooleanRowHit W X H L B q x w)) ∨
         ∃ P Q, GhPrefixTable (M:=N) S P ∧ GhPrefixTable (M:=N) S Q ∧
           ∀ x, N.mem x R → (N.mem x A ↔ GhPrefixLess W w δ S X H L B q P Q x)) := by
  have nad : AD_d J := by
    have fs' := image_fseq_l W Z e.map e.inj e.full nr.1 real.1 fs
    apply (ad_iff_l J W.1 nr fs).mpr
    intro D dr
    exact (Wadge.det_absolute Z W inner nr fs real D).mpr
      ((ad_iff_l I Z.1 real fs').mp ad _ ((image_subset_iff_l e.map e.inj e.full).mpr dr))
  obtain ⟨D,neg⟩ := cm_exists_l (ZF.modelsKP W) R A
  let m := FullMap.identity N
  have ident : Im_d m.map := ⟨m.inj,m.full,fun a _ => ⟨a,rfl⟩⟩
  obtain ⟨μ,mt,bound⟩ := gh_local_delta_bound W W m ident nr th nr fs (B:=A) (D:=D)
  obtain ⟨δ,_,md,wd,dt,_⟩ := gh_reflecting_ranks W nr th mt A
  have od := th.1.mem dt
  have od' := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp od
  refine ⟨δ,wd,dt,?_⟩
  intro κ T E C F root ord sub wf rt labels den
  obtain ⟨G,wg,read,sem,_⟩ := gh_infinitary_boolean_prune Z (R:=e.map R) (N:=C) (F:=F) ord sub wf
  obtain ⟨U,nu,cut⟩ := gh_infinitary_cut Z ord sub wg od' rt
  rcases cut with ru|⟨a,h,_,ix,edges,initial⟩
  · obtain ⟨h,fh,law⟩ := ZF.exists_constantFunction Z I (source:=e.map δ) rt
    obtain ⟨X,H,L,B,q,g,hit⟩ := gh_infinitary_local_row Z W e nr th wd dt fs real ad
      (C:=C) ord sub wg labels nu fh (fun i b ib => ((law i b).mp ib).2.symm ▸ ru)
    refine ⟨X,H,L,B,q,g,.inl ?_⟩
    intro x xr
    obtain ⟨V,v,_⟩ := bsem_exists_unique_l I Z wf C F (e.map x)
    have rr := e.mem.mpr xr
    exact e.mem.symm.trans ((den _ rr V v).trans (hit x V ((sem _ rr V).mp v) w root
      ((law _ _).mpr ⟨e.mem.mpr wd,rfl⟩)).symm)
  · obtain ⟨X,H,L,B,q,g,hit⟩ := gh_infinitary_local_row Z W e nr th wd dt fs real ad
      (C:=C) ord sub wg labels nu ix.1 (fun i b ib => (edges i b ib).1)
    refine ⟨X,H,L,B,q,g,.inr (reduce_row W nr fs nad ar neg (fun α r => bound α (.inr r)) od wd md ?_)⟩
    intro i hi
    obtain ⟨b,_,ib⟩ := ix.1.2.2 _ (e.mem.mpr hi)
    obtain ⟨_,x,xr,_,_,V,ev,bv,first⟩ := (read b a).mp (edges _ b ib).2
    obtain ⟨y,yr,rfl⟩ := (e.full R x).mp xr
    have gv := (sem _ xr V).mp ev
    refine ⟨y,yr,(hit y V gv i b ib).mpr bv,?_⟩
    intro j ji jy
    obtain ⟨c,ct,jc⟩ := ix.1.2.2 _ (e.mem.mpr (od.transitive i hi j ji))
    have ca := (edges _ c jc).2
    have cb := (initial _ b ib c ct ca).mpr ⟨_,e.mem.mpr ji,jc⟩
    obtain ⟨_,_,_,_,ce,_⟩ := (read c a).mp ca
    exact first c cb ct ce ((hit y V gv j c jc).mp jy)

theorem gh_infinitary_compression {w R S θ A : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (th : Theta J R θ)
    (fs : Fseq_space_d J w w S) (real : Baire_d I (e.map w) (e.map R)) (ad : AD_d I)
    (ar : N.MemberSubset A R) {κ T E C F root : M.Domain}
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E) (rt : M.mem root T)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s (e.map S))
    (den : ∀ x, M.mem x (e.map R) → ∀ V, Bsem_d I T E C F x V → (M.mem x (e.map A) ↔ M.mem root V)) :
    GhCompressedBoolean W w R S θ A := by
  obtain ⟨δ,wd,dt,all⟩ := gh_infinitary_uniform_compression Z W e inner nr th fs real ad ar
  obtain ⟨X,H,L,B,q,g,read⟩ := all κ T E C F root ord sub wf rt labels den
  exact ⟨δ,X,H,L,B,q,wd,dt,g,read⟩

#print axioms gh_infinitary_uniform_compression
#print axioms gh_infinitary_compression
end UltimateL.Intro.RankMarker
