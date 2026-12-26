import UltimateL_WoodinGHLarsonRelabelFormula
import UltimateL_WoodinGHLarsonBooleanSource

/-! The relative model makes the numbered code by native reindexing.
Its edge, row, and name graphs keep exactly the same readout in the
ambient model. In particular, no new subset of a row's alphabet can
satisfy that row's exact membership law. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

include Z W in
theorem gh_larson_name_full_pull {τ : N.Domain} {p i a : M.Domain}
    (h : GhLarsonNamePair (e.map τ) p i a) :
    ∃ q j b, GhLarsonNamePair τ q j b ∧ e.map q=p ∧ e.map j=i ∧ e.map b=a := by
  obtain ⟨t,it,pt⟩ := h
  obtain ⟨q,u,qu,rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full τ _ _ pt
  obtain ⟨j,b,jb,rfl,rfl⟩ := image_kpair_pull_l K₀ Z.1 e.map e.inj e.full it
  exact ⟨q,j,b,⟨u,jb,qu⟩,rfl,rfl,rfl⟩

include Z W in
theorem gh_larson_name_full_push {τ p i a : N.Domain} (h : GhLarsonNamePair τ p i a) :
    GhLarsonNamePair (e.map τ) (e.map p) (e.map i) (e.map a) := by
  obtain ⟨t,it,pt⟩ := h
  exact ⟨e.map t,image_kpair_l e.map e.full it,
    (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 p t τ).mp pt⟩

include Z W in
theorem gh_larson_relabel_row_full {α ep C V : N.Domain}
    (read : GhLarsonRelabelRow (M:=N) α ep C V) :
    GhLarsonRelabelRow (M:=M) (e.map α) (e.map ep) (e.map C) (e.map V) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  intro i
  constructor
  · intro iv
    obtain ⟨j,jv,rfl⟩ := (e.full V i).mp iv
    obtain ⟨jα,p,pc,jp⟩ := (read j).mp jv
    exact ⟨e.mem.mpr jα,e.map p,e.mem.mpr pc,(entry j p ep).mp jp⟩
  · rintro ⟨ia,p,pc,ip⟩
    obtain ⟨i',ia',rfl⟩ := (e.full α i).mp ia
    obtain ⟨p',pc',rfl⟩ := (e.full C p).mp pc
    exact e.mem.mpr ((read i').mpr ⟨ia',p',pc',(entry i' p' ep).mpr ip⟩)

include Z W in
set_option maxHeartbeats 2500000 in
theorem gh_larson_ordinal_relabel_full
    {w α β P C Q B τ ep er Q' B' τ' : N.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=N) w α β P C Q B τ ep er Q' B' τ') :
    GhLarsonOrdinalRelabel (M:=M) (e.map w) (e.map α) (e.map β) (e.map P) (e.map C)
      (e.map Q) (e.map B) (e.map τ) (e.map ep) (e.map er) (e.map Q') (e.map B') (e.map τ') := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have pull := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    constructor
    · intro ij
      obtain ⟨i',j',ij',rfl,rfl⟩ := pull ij
      obtain ⟨p,q,ip,jq,pq⟩ := (rel.order i' j').mp ij'
      exact ⟨_,_,(entry i' p ep).mp ip,(entry j' q ep).mp jq,(entry p q Q).mp pq⟩
    · rintro ⟨p,q,ip,jq,pq⟩
      obtain ⟨i',p',ip',rfl,rfl⟩ := pull ip
      obtain ⟨j',q',jq',rfl,rfl⟩ := pull jq
      exact (entry i' j' Q').mp ((rel.order i' j').mpr ⟨p',q',ip',jq',(entry p' q' Q).mpr pq⟩)
  · intro j V
    constructor
    · intro jr
      obtain ⟨j',V',jr',rfl,rfl⟩ := pull jr
      obtain ⟨s,D,js,sd,row⟩ := (rel.rows j' V').mp jr'
      exact ⟨_,_,(entry j' s er).mp js,(entry s D B).mp sd,gh_larson_relabel_row_full Z W e row⟩
    · rintro ⟨s,D,js,sd,row⟩
      obtain ⟨j',s',js',rfl,rfl⟩ := pull js
      obtain ⟨s'',D',sd',eq,rfl⟩ := pull sd
      have sd0 : Rd_entry_d s' D' B := e.inj eq ▸ sd'
      obtainₛ V',vv := ⟪i ∈ α | ∃ p ∈ D', rd_entry0_sat_l(i,p,ep)⟫
      have vv' : GhLarsonRelabelRow (M:=N) α ep D' V' := vv
      have same := Z.1.eq_of_same_members V (e.map V') fun i =>
        (row i).trans (gh_larson_relabel_row_full Z W e vv' i).symm
      exact same.symm ▸ (entry j' V' B').mp ((rel.rows j' V').mpr ⟨s',D',js',sd0,vv'⟩)
  · intro i n m
    constructor
    · intro h
      obtain ⟨i',n',m',h',rfl,rfl,rfl⟩ := gh_larson_name_full_pull Z W e h
      obtain ⟨p,ip,np⟩ := (rel.name i' n' m').mp h'
      exact ⟨_,(entry i' p ep).mp ip,gh_larson_name_full_push Z W e np⟩
    · rintro ⟨p,ip,np⟩
      obtain ⟨i',p',ip',rfl,rfl⟩ := pull ip
      obtain ⟨p'',n',m',np',eq,rfl,rfl⟩ := gh_larson_name_full_pull Z W e np
      exact gh_larson_name_full_push Z W e
        ((rel.name i' n' m').mpr ⟨p',ip',e.inj eq ▸ np'⟩)
  · intro u uq
    obtain ⟨u',uq',rfl⟩ := (e.full Q' u).mp uq
    obtain ⟨i,j,ij⟩ := rel.orderPairs u' uq'
    exact ⟨_,_,image_kpair_l e.map e.full ij⟩
  · intro u uq
    obtain ⟨u',uq',rfl⟩ := (e.full τ' u).mp uq
    obtain ⟨i,t,n,m,uit,tnm⟩ := rel.namePairs u' uq'
    exact ⟨_,_,_,_,image_kpair_l e.map e.full uit,image_kpair_l e.map e.full tnm⟩

include Z W in
theorem gh_larson_domain_full {B C : N.Domain} (d : N.IsDomainOf J C B) :
    M.IsDomainOf I (e.map C) (e.map B) := by
  intro s
  constructor
  · intro ss
    obtain ⟨s',ss',rfl⟩ := (e.full C s).mp ss
    obtain ⟨D,sd⟩ := (d s').mp ss'
    exact ⟨e.map D,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 s' D B).mp sd⟩
  · rintro ⟨D,sd⟩
    obtain ⟨s',D',sd',rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full B _ _ sd
    exact e.mem.mpr ((d s').mpr ⟨D',sd'⟩)

theorem gh_larson_union_full {A α β : N.Domain} (u : N.IsUnionOfTwo A α β) :
    M.IsUnionOfTwo (e.map A) (e.map α) (e.map β) := by
  intro a
  constructor
  · intro aa
    obtain ⟨i,ia,rfl⟩ := (e.full A a).mp aa
    exact ((u i).mp ia).elim (fun h => .inl (e.mem.mpr h)) (fun h => .inr (e.mem.mpr h))
  · rintro (aα|aβ)
    · obtain ⟨i,iα,rfl⟩ := (e.full α a).mp aα
      exact e.mem.mpr ((u i).mpr (.inl iα))
    · obtain ⟨i,iβ,rfl⟩ := (e.full β a).mp aβ
      exact e.mem.mpr ((u i).mpr (.inr iβ))

#print axioms gh_larson_ordinal_relabel_full
end UltimateL.Intro.RankMarker
