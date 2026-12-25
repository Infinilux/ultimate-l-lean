import UltimateL_WoodinGHSlidingBlockPrefix
import UltimateL_WoodinGHSlidingAddWindow

/-! Recover both coordinates of a bounded initial ordinal segment
in a Ready carrier at the boundary β = ζ · ω. The internal finite
graph of true block starts is supplied by the prefix construction;
only bounded interval addition is used to form the two graphs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z
local_alias "J" => kp_pair_l K

private set_predicate GhSlidingBlockAt / ghSlidingBlockAt_m (χ L D d k i) in M :=
  ⟪∃ a ∈ χ, rd_entry0_sat_l(k,a,L) ∧ GhSlideAdd(D,d,a,i)⟫

private theorem sliding_block_at_delta {n} (χ L D d k i : Term n) :
    (ghSlidingBlockAt_m χ L D d k i).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (gh_slide_add_delta ..))

private set_predicate GhSlidingBlockIndex / ghSlidingBlockIndex_m (h w ζ χ L D p) in M :=
  ⟪∃ d ∈ h, ∃ k ∈ w, kpair0_sat_l(p,d,k) ∧ ∃ i ∈ ζ, GhSlidingBlockAt(χ,L,D,d,k,i)⟫

private set_predicate GhSlidingBlockOffset / ghSlidingBlockOffset_m (h w ζ χ L D p) in M :=
  ⟪∃ d ∈ h, ∃ i ∈ ζ, kpair0_sat_l(p,d,i) ∧ ∃ k ∈ w, GhSlidingBlockAt(χ,L,D,d,k,i)⟫

private theorem sliding_block_index_delta {n} (h w ζ χ L D p : Term n) :
    (ghSlidingBlockIndex_m h w ζ χ L D p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (sliding_block_at_delta ..))))

private theorem sliding_block_offset_delta {n} (h w ζ χ L D p : Term n) :
    (ghSlidingBlockOffset_m h w ζ χ L D p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (sliding_block_at_delta ..))))

include Z in
private theorem block_function_cut {S β U h Y : M.Domain} {n : Nat}
    (trS : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (hu : M.mem h U) (yu : M.mem Y U)
    (φ : Delta0UnarySchema n) (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) U)
    (P : M.Domain → M.Domain → Prop)
    (sat : ∀ p, φ.toUnarySchema.denote ρ p ↔
      ∃ d, M.mem d h ∧ ∃ y, M.mem y Y ∧ KPair_d M p d y ∧ P d y)
    (total : ∀ d, M.mem d h → ∃ y, M.mem y Y ∧ P d y)
    (uniq : ∀ d y z, M.mem d h → M.mem y Y → M.mem z Y → P d y → P d z → y=z) :
    ∃ F, M.mem F U ∧ M.IsSetFunctionFromTo J F h Y ∧
      ∀ d y, Rd_entry_d d y F ↔ M.mem d h ∧ M.mem y Y ∧ P d y := by
  obtain ⟨D,du,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) hu yu
  obtain ⟨F,fu,cut⟩ := plain_jensen_limit_separation Z lim trS lev du φ ρ par
  have read d y : Rd_entry_d d y F ↔ M.mem d h ∧ M.mem y Y ∧ P d y := by
    constructor
    · rintro ⟨p,dp,pf⟩
      obtain ⟨d',dh,y',hy,dp',hp⟩ := (sat p).mp ((cut p).mp pf).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M dp dp'
      exact ⟨dh,hy,hp⟩
    · rintro ⟨dh,hy,hp⟩
      obtain ⟨p,dp⟩ := J.total d y
      exact ⟨p,dp,(cut p).mpr ⟨(prod p).mpr ⟨d,dh,y,hy,dp⟩,
        (sat p).mpr ⟨d,dh,y,hy,dp,hp⟩⟩⟩
  have typed d (dh : M.mem d h) : ∃ y, M.mem y Y ∧ Rd_entry_d d y F := by
    obtain ⟨y,hy,ok⟩ := total d dh
    exact ⟨y,hy,(read d y).mpr ⟨dh,hy,ok⟩⟩
  refine ⟨F,fu,⟨⟨?_,?_⟩,?_,typed⟩,read⟩
  · intro p pf
    obtain ⟨d,_,y,_,dp,_⟩ := (sat p).mp ((cut p).mp pf).2
    exact ⟨d,y,dp⟩
  · intro d y z dy dz
    have q := (read d y).mp dy
    have r := (read d z).mp dz
    exact uniq d y z q.1 q.2.1 r.2.1 q.2.2 r.2.2
  · intro d
    exact ⟨fun dh => (typed d dh).imp fun _ h => h.2,fun ⟨y,dy⟩ => ((read d y).mp dy).1⟩

set_option maxHeartbeats 1600000 in
theorem gh_sliding_split_blocks_of_add_window {S β U w ζ h n χ L D : M.Domain}
    (hw : M.IsOmega w) (trS : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (wz : M.mem w ζ) (zb : M.mem ζ β) (nw : M.mem n w) (χb : M.mem χ β) (hχ : M.mem h χ)
    (cm : M.IsOrdinalMultiplication J χ ζ n) (lU : M.mem L U)
    (starts : ∀ k a, Rd_entry_d k a L ↔ M.mem k n ∧ M.IsOrdinalMultiplication J a ζ k)
    (du : M.mem D U)
    (add : ∀ a d i, M.mem a χ → M.mem d χ → M.MemberSubset i ζ → M.IsOrdinal i →
      (GhSlideAdd D d a i ↔ M.IsOrdinalAddition J d a i)) :
    ∃ K' T, M.mem K' U ∧ M.mem T U ∧ M.IsSetFunctionFromTo J K' h w ∧
      M.IsSetFunctionFromTo J T h ζ ∧
      ∀ d e k i, Rd_entry_d d k K' → Rd_entry_d e k K' →
        Rd_entry_d d i T → Rd_entry_d e i T → d=e := by
  have ow := hw.isOrdinal K
  have oz := lim.1.mem zb
  have on := ow.mem nw
  have oχ := lim.1.mem χb
  have inside := ja_ordinal_subset_l K₁ trS lev.1 lev.2
  have hU := inside h (lim.1.transitive χ χb h hχ)
  have wU := inside w (lim.1.transitive ζ zb w wz)
  have ζU := inside ζ zb
  have χU := inside χ χb
  have hsub := oχ.transitive.memberSubset hχ
  have decode d k i (dh : M.mem d h) (iz : M.mem i ζ) :
      GhSlidingBlockAt χ L D d k i ↔ ∃ a, M.mem a χ ∧
        Rd_entry_d k a L ∧ M.IsOrdinalAddition J d a i := by
    exact exists_congr fun a => and_congr_right fun aχ => and_congr_right fun _ =>
      add a d i aχ (hsub d dh) (oz.transitive i iz) (oz.mem iz)
  have trueAt {d k i : M.Domain} (dh : M.mem d h) (iz : M.mem i ζ)
      (at' : GhSlidingBlockAt χ L D d k i) :
      ∃ a, M.IsOrdinalMultiplication J a ζ k ∧ M.IsOrdinalAddition J d a i := by
    obtain ⟨a,_,ka,ai⟩ := (decode d k i dh iz).mp at'
    exact ⟨a,((starts k a).mp ka).2,ai⟩
  have total d (dh : M.mem d h) :
      ∃ k i, M.mem k w ∧ M.mem i ζ ∧ GhSlidingBlockAt χ L D d k i := by
    obtain ⟨k,kn,a,am,i,iz,ai⟩ :=
      (ZF.ordinalMultiplication_mem_iff Z J oz on cm).mp (hsub d dh)
    obtain ⟨z,ze,zw⟩ := hw.1.1
    have aχ := (ZF.ordinalMultiplication_mem_iff Z J oz on cm).mpr
      ⟨k,kn,a,am,z,oz.transitive w wz z zw,(ZF.ordinalAddition_zero_iff Z J ze).mpr rfl⟩
    exact ⟨k,i,ow.transitive n nw k kn,iz,
      (decode d k i dh iz).mpr ⟨a,aχ,(starts k a).mpr ⟨kn,am⟩,ai⟩⟩
  have unique {d k l i j : M.Domain} (dh : M.mem d h) (kw : M.mem k w) (lw : M.mem l w)
      (iz : M.mem i ζ) (jz : M.mem j ζ)
      (p : GhSlidingBlockAt χ L D d k i) (q : GhSlidingBlockAt χ L D d l j) :
      k=l ∧ i=j := by
    obtain ⟨a,am,ai⟩ := trueAt dh iz p
    obtain ⟨b,bm,bj⟩ := trueAt dh jz q
    exact ZF.ordinalMultiplication_block_coordinates_unique Z J oz ⟨w,wz⟩
      (ow.mem kw) (ow.mem lw) am bm iz jz ai bj
  let ρ : Env M 6 := ⟨fun j => [h,w,ζ,χ,L,D].get j,fun _ => h⟩
  have par : ∀ j, M.mem (ρ.bound j) U :=
    Fin.cases hU (Fin.cases wU (Fin.cases ζU (Fin.cases χU (Fin.cases lU (Fin.cases du (fun j => j.elim0))))))
  let φK : Delta0UnarySchema 6 := {
    code := closedₛ ghSlidingBlockIndex_m (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ sliding_block_index_delta .. }
  let φT : Delta0UnarySchema 6 := {
    code := closedₛ ghSlidingBlockOffset_m (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ sliding_block_offset_delta .. }
  obtain ⟨K',ku,kf,kr⟩ := block_function_cut Z trS lim lev hU wU φK ρ par
    (fun d k => ∃ i, M.mem i ζ ∧ GhSlidingBlockAt χ L D d k i)
    (fun p => by simp only [schema_read,φK,ghSlidingBlockIndex_sat_l Z.1]; rfl)
    (fun d dh => by obtain ⟨k,i,kw,iz,ok⟩ := total d dh; exact ⟨k,kw,i,iz,ok⟩)
    (fun d k l dh kw lw ⟨i,iz,ok⟩ ⟨j,jz,ql⟩ => (unique dh kw lw iz jz ok ql).1)
  obtain ⟨T,tu,tf,tr⟩ := block_function_cut Z trS lim lev hU ζU φT ρ par
    (fun d i => ∃ k, M.mem k w ∧ GhSlidingBlockAt χ L D d k i)
    (fun p => by simp only [schema_read,φT,ghSlidingBlockOffset_sat_l Z.1]; rfl)
    (fun d dh => by obtain ⟨k,i,kw,iz,ok⟩ := total d dh; exact ⟨i,iz,k,kw,ok⟩)
    (fun d i j dh iz jz ⟨k,kw,ok⟩ ⟨l,lw,ql⟩ => (unique dh kw lw iz jz ok ql).2)
  have combine d k i (dk : Rd_entry_d d k K') (di : Rd_entry_d d i T) :
      ∃ a, M.IsOrdinalMultiplication J a ζ k ∧ M.IsOrdinalAddition J d a i := by
    obtain ⟨dh,kw,j,jz,dj⟩ := (kr d k).mp dk
    obtain ⟨_,iz,l,lw,dl⟩ := (tr d i).mp di
    have ji := (unique dh kw lw jz iz dj dl).2
    exact trueAt dh iz (ji ▸ dj)
  refine ⟨K',T,ku,tu,kf,tf,fun d e k i dk ek di ei => ?_⟩
  obtain ⟨a,am,da⟩ := combine d k i dk di
  obtain ⟨b,bm,eb⟩ := combine e k i ek ei
  obtain ⟨_,_,same⟩ := ZF.ordinalMultiplication_existsUnique Z J ζ (ow.mem (kf.output_mem_of_pairMember dk))
  obtain rfl := (same a am).trans (same b bm).symm
  obtain ⟨_,_,same⟩ := ZF.ordinalAddition_existsUnique Z J a (oz.mem (tf.output_mem_of_pairMember di))
  exact (same d da).trans (same e eb).symm

set_option maxHeartbeats 1200000 in
theorem gh_sliding_split_blocks {S β U w ζ h : M.Domain}
    (hw : M.IsOmega w) (trS : M.TransitiveSet S) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (wz : M.mem w ζ) (zb : M.mem ζ β) (hb : M.mem h β)
    (mul : M.IsOrdinalMultiplication J β ζ w) :
    ∃ K' T, M.mem K' U ∧ M.mem T U ∧ M.IsSetFunctionFromTo J K' h w ∧
      M.IsSetFunctionFromTo J T h ζ ∧
      ∀ d e k i, Rd_entry_d d k K' → Rd_entry_d e k K' →
        Rd_entry_d d i T → Rd_entry_d e i T → d=e := by
  obtain ⟨n,χ,L,nw,χb,hχ,cm,lU,_,starts⟩ := gh_sliding_block_prefix Z hw trS lev su ready wz zb hb mul
  have tr := ja_transitive_l S K₁ trS lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tr su ready
  have cross := limit_cross_values_of_native Z lim.1 tr su (fun a ab => ((ht a).mp ab).1) ready.2.1
  obtain ⟨D,du,add⟩ := gh_sliding_add_window Z trS lim lev ht cross χb zb
  exact gh_sliding_split_blocks_of_add_window Z hw trS lim lev wz zb nw χb hχ cm lU starts du add

#print axioms gh_sliding_split_blocks_of_add_window
#print axioms gh_sliding_split_blocks
end UltimateL.Intro.RankMarker
