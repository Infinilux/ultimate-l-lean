import UltimateL_WoodinTailGeometry
import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # Absorbing a small extension at a genuine ordinary Lévy coordinate
The top coordinate of the finite-graph collapse at κ+1 is not the
finite-sequence forcing literally. The comparison below tags every
sequence entry with its actual Lévy position, and fills the holes in
each finite partial row to prove that the tagged image is dense.
This is the reusable geometry from the repository’s main-branch `UltimateL_LevyRowAbsorption`, kept separate from the countable-tower clients.
-/

namespace UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate RowCell / rowCell_m (κ a n y) in M :=
  ⟪∃ x, kpair_sat_l(x,κ,n) ∧ kpair_sat_l(a,x,y)⟫

set_predicate RowValue / rowValue_m (κ p n y) in M :=
  ⟪∃ a ∈ p, RowCell(κ,a,n,y)⟫

set_predicate Tagged / tagged_m (κ s p) in M :=
  ⟪∀ a, a ∈ p ↔ ∃ n y, entry_sat_l(n,y,s) ∧ RowCell(κ,a,n,y)⟫

include C in
private theorem cell_unique {κ a b n y : M.Domain} (ca : RowCell κ a n y)
    (cb : RowCell κ b n y) : a = b := by
  obtain ⟨x,hx,ha⟩ := ca
  obtain ⟨v,hv,hb⟩ := cb
  cases kpair_unique_l M Z.1 hx hv
  exact kpair_unique_l M Z.1 ha hb

private theorem cell_injective {κ a n m y z : M.Domain} (ca : RowCell κ a n y)
    (cb : RowCell κ a m z) : n = m ∧ y = z := by
  obtain ⟨x,hx,ha⟩ := ca
  obtain ⟨v,hv,hb⟩ := cb
  obtain ⟨xv,yz⟩ := kpair_injective_l M ha hb
  subst v
  exact ⟨(kpair_injective_l M hx hv).2,yz⟩

include C in
private theorem cell_exists (κ n y : M.Domain) : ∃ a, RowCell κ a n y := by
  obtain ⟨x,hx⟩ := I.total κ n
  obtain ⟨a,ha⟩ := I.total x y
  exact ⟨a,x,hx,ha⟩

variable {w κ β K₀ P₀ U₀ K P U B T : M.Domain}
variable (low : Levy Z w κ K₀ P₀ U₀) (high : Levy Z w β K P U)
variable (tail : OrdinaryTail K₀ P B T)

include low high tail in
private theorem last_cell (succ : M.SuccessorOf β κ) {p a : M.Domain}
    (hp : M.mem p B) (ha : M.mem a p) :
    ∃ n y, M.mem n w ∧ M.mem y κ ∧ RowCell κ a n y := by
  have hP := (tail.conditions p).mp hp
  obtain ⟨fn,val⟩ := (high.conditions p).mp hP.1
  obtain ⟨x,y,xy⟩ := fn.1.1.1 a ha
  have xy' := (prep_kpair_iff_l Z.1 I _ _ _).mp xy
  obtain ⟨α,hα,n,hn,pair,yy⟩ := val x y ⟨a,xy',ha⟩
  rcases (succ α).mp hα with h | eq
  · have xK := (low.positions x).mpr ⟨α,h,n,hn,(prep_kpair_iff_l Z.1 I _ _ _).mpr pair⟩
    exact (hP.2 a ha ⟨x,xK,y,xy'⟩).elim
  · cases Z.1.eq_of_same_members α κ eq
    exact ⟨n,y,hn,yy,x,pair,xy'⟩

include low high tail in
private theorem read_last (succ : M.SuccessorOf β κ) {p : M.Domain} (hp : M.mem p B) :
    (∀ n y, RowValue κ p n y → M.mem n w ∧ M.mem y κ) ∧
    ∀ n y z, RowValue κ p n y → RowValue κ p n z → y = z := by
  constructor
  · rintro n y ⟨a,ha,h⟩
    obtain ⟨m,z,hm,hz,h'⟩ := last_cell C low high tail succ hp ha
    obtain ⟨rfl,rfl⟩ := cell_injective h h'
    exact ⟨hm,hz⟩
  · rintro n y z ⟨a,ha,x,c₁,c₂⟩ ⟨b,hb,v,c₃,c₄⟩
    cases kpair_unique_l M Z.1 c₁ c₃
    have fn := ((high.conditions p).mp ((tail.conditions p).mp hp).1).1.1.1
    exact fn.2 x y z ⟨a,(prep_kpair_iff_l Z.1 I _ _ _).mpr c₂,ha⟩
      ⟨b,(prep_kpair_iff_l Z.1 I _ _ _).mpr c₄,hb⟩

include low high tail in
private theorem last_index_bound (hw : M.IsOmega w) (succ : M.SuccessorOf β κ)
    {p : M.Domain} (hp : M.mem p B) :
    ∃ m, M.mem m w ∧ ∀ n y, RowValue κ p n y → M.mem n m := by
  have zf := Z
  obtainₛ D, dom, F, fn, graph := ⟪a ∈ p ↦ n | ∃ y, RowCell(κ,a,n,y)⟫ using I
  case total =>
    intro a ha
    obtain ⟨n,y,_,_,c⟩ := last_cell C low high tail succ hp ha
    exact ⟨n,y,c⟩
  case unique =>
    rintro a _ n m ⟨y,cy⟩ ⟨z,cz⟩
    exact (cell_injective cy cz).1
  have fd := ZF.finite_image_l I Z hw
    ((high.conditions p).mp ((tail.conditions p).mp hp).1).1.2 fn
    (fun n hn => by
      obtain ⟨a,ha,rest⟩ := (dom n).mp hn
      exact ⟨a,ha,(graph a n).mpr ⟨ha,rest⟩⟩)
  obtain ⟨m,hm,bound⟩ := ZF.finite_nat_bound_l I Z hw fd (fun n hn => by
    obtain ⟨a,ha,y,h⟩ := (dom n).mp hn
    exact (read_last C low high tail succ hp).1 n y ⟨a,ha,h⟩ |>.1)
  exact ⟨m,hm,fun n y ⟨a,ha,h⟩ => bound n ((dom n).mpr ⟨a,ha,y,h⟩)⟩

include low high tail in
private theorem tagged_exists (hw : M.IsOmega w) (ob : M.IsOrdinal β)
    (succ : M.SuccessorOf β κ) {s m : M.Domain} (hm : M.mem m w)
    (fs : M.IsSetFunctionFromTo I s m κ) : ∃ p, M.mem p B ∧ Tagged κ s p := by
  have zf := Z
  obtainₛ p, cells, F, fn, graph := ⟪n ∈ m ↦ a | ∃ y, entry_sat_l(n,y,s) ∧ RowCell(κ,a,n,y)⟫ using I
  case total =>
    intro n hn
    obtain ⟨y,_,iy⟩ := fs.2.2 n hn
    obtain ⟨a,cell⟩ := cell_exists C κ n y
    exact ⟨a,y,iy,cell⟩
  case unique =>
    rintro n _ a b ⟨y,iy,cy⟩ ⟨z,iz,cz⟩
    cases fs.1.2 n y z iy iz
    exact cell_unique C cy cz
  have tag : Tagged κ s p := fun a => (cells a).trans
    ⟨fun ⟨n,_,y,iy,ca⟩ => ⟨n,y,iy,ca⟩,fun ⟨n,y,iy,ca⟩ => ⟨n,fs.input_mem_of_pairMember iy,y,iy,ca⟩⟩
  have fin := ZF.finite_image_l I Z hw
    (show Finite_d I w m from ⟨m,hm,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) fn
    (fun a ha => by
      obtain ⟨n,hn,h⟩ := (cells a).mp ha
      exact ⟨n,hn,(graph n a).mpr ⟨hn,h⟩⟩)
  have entry {x y : M.Domain} (xy : Entry_d M x y p) :
      ∃ n, M.mem n w ∧ KPair_d M x κ n ∧ Entry_d M n y s := by
    obtain ⟨a,code,ha⟩ := xy
    obtain ⟨n,z,nz,v,vc,ca⟩ := (tag a).mp ha
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code ca
    exact ⟨n,hw.transitive (ZF.modelsKP Z) m hm n (fs.input_mem_of_pairMember nz),vc,nz⟩
  have pf : Pfn_d I K β p := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨_,y,_,x,_,ca⟩ := (tag a).mp ha
      exact ⟨x,y,(prep_kpair_iff_l Z.1 I _ _ _).mpr ca⟩
    · rintro x y z ⟨a,ca,ha⟩ ⟨b,cb,hb⟩
      obtain ⟨n,_,cx,ny⟩ := entry ⟨a,(prep_kpair_iff_l Z.1 I _ _ _).mp ca,ha⟩
      obtain ⟨k,_,cx',kz⟩ := entry ⟨b,(prep_kpair_iff_l Z.1 I _ _ _).mp cb,hb⟩
      cases (kpair_injective_l M cx cx').2
      exact fs.1.2 n y z ny kz
    · rintro x y ⟨a,ca,ha⟩
      obtain ⟨n,nw,cx,ny⟩ := entry ⟨a,(prep_kpair_iff_l Z.1 I _ _ _).mp ca,ha⟩
      exact ⟨(high.positions x).mpr ⟨κ,succ.predecessor_mem,n,nw,(prep_kpair_iff_l Z.1 I _ _ _).mpr cx⟩,
        ob.transitive κ succ.predecessor_mem y (fs.output_mem_of_pairMember ny)⟩
  have hp : M.mem p P := (high.conditions p).mpr ⟨⟨pf,fin⟩,fun x y h => by
    obtain ⟨n,nw,cx,ny⟩ := entry h
    exact ⟨κ,succ.predecessor_mem,n,nw,cx,fs.output_mem_of_pairMember ny⟩⟩
  exact ⟨p,(tail.conditions p).mpr ⟨hp,fun a ha ⟨x,xK,y,ca⟩ => by
    obtain ⟨_,_,cx,_⟩ := entry ⟨a,ca,ha⟩
    obtain ⟨α,ak,_,_,cx'⟩ := (low.positions x).mp xK
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ ((kpair_injective_l M
      ((prep_kpair_iff_l Z.1 I _ _ _).mp cx') cx).1 ▸ ak)⟩,tag⟩

include low high tail in
private theorem complete_last (hw : M.IsOmega w) (ob : M.IsOrdinal β) (succ : M.SuccessorOf β κ)
    {v : M.Domain} (vk : M.mem v κ) {p : M.Domain} (hp : M.mem p B) :
    ∃ m s t, M.mem m w ∧ M.IsSetFunctionFromTo I s m κ ∧ M.mem t B ∧ Tagged κ s t ∧ M.MemberSubset p t := by
  classical
  have zf := Z
  obtain ⟨m,hm,bound⟩ := last_index_bound C low high tail hw succ hp
  have read := read_last C low high tail succ hp
  obtainₛ s, fs, graph := ⟪n ∈ m ↦ y ∈ κ | RowValue(κ,p,n,y) ∨
    ((¬ ∃ z, RowValue(κ,p,n,z)) ∧ y = v)⟫ using I
  case total =>
    intro n _
    by_cases h : ∃ y, RowValue κ p n y
    · obtain ⟨y,h⟩ := h
      exact ⟨y,.inl h⟩
    · exact ⟨v,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro n _ y z (hy | ⟨no,rfl⟩) (hz | ⟨no',rfl⟩)
    · exact read.2 n y z hy hz
    · exact (no' ⟨y,hy⟩).elim
    · exact (no ⟨z,hz⟩).elim
    · rfl
  case bound =>
    rintro n y _ (h | ⟨_,rfl⟩)
    · exact (read.1 n y h).2
    · exact vk
  obtain ⟨t,ht,tag⟩ := tagged_exists C low high tail hw ob succ hm fs
  exact ⟨m,s,t,hm,fs,ht,tag,fun a ha => by
    obtain ⟨n,y,_,_,ca⟩ := last_cell C low high tail succ hp ha
    have v₀ : RowValue κ p n y := ⟨a,ha,ca⟩
    exact (tag a).mpr ⟨n,y,(graph n y).mpr ⟨bound n y v₀,.inl v₀⟩,ca⟩⟩

private theorem tagged_mono {κ s s' p p' : M.Domain} (h : Tagged κ s p) (h' : Tagged κ s' p')
    (sub : M.MemberSubset s s') : M.MemberSubset p p' := by
  intro a ha
  obtain ⟨n,y,⟨b,c,hb⟩,ca⟩ := (h a).mp ha
  exact (h' a).mpr ⟨n,y,⟨b,c,sub b hb⟩,ca⟩

private theorem tagged_reflect {κ s s' p p' : M.Domain} (h : Tagged κ s p) (h' : Tagged κ s' p')
    (rel : ∀ b, M.mem b s → ∃ n y, I.Codes b n y) (sub : M.MemberSubset p p') : M.MemberSubset s s' := by
  intro b hb
  obtain ⟨n,y,cb⟩ := rel b hb
  obtain ⟨a,ca⟩ := cell_exists C κ n y
  have cb' := (prep_kpair_iff_l Z.1 I _ _ _).mp cb
  have ha := sub a ((h a).mpr ⟨n,y,⟨b,cb',hb⟩,ca⟩)
  obtain ⟨n',y',⟨b',c',hb'⟩,ca'⟩ := (h' a).mp ha
  obtain ⟨rfl,rfl⟩ := cell_injective ca' ca
  exact kpair_unique_l M Z.1 c' cb' ▸ hb'

include low high tail in
/-- Genuine dense embedding of the finite sequences on κ into the exact
last coordinate of the original finite-function forcing. The image is
dense, not necessarily all rows (partial functions can have holes). -/
theorem ordinary_last_row_dense (hw : M.IsOmega w) (ob : M.IsOrdinal β)
    (succ : M.SuccessorOf β κ) (inh : ∃ v, M.mem v κ) {A S : M.Domain}
    (space : Fseq_space_d I w κ A)
    (ord : ∀ s t, Entry_d M s t S ↔ M.mem s A ∧ M.mem t A ∧ M.MemberSubset t s) :
    ∃ F, Dmap_d A S A B T B F ∧
      ∀ s p, Entry_d M s p F ↔ M.mem s A ∧ Tagged κ s p := by
  have zf := Z
  obtainₛ (point) F, fn, gr := ⟪s ∈ A ↦ p ∈ B | Tagged(κ,s,p)⟫ using I
  case value =>
    intro s hs
    obtain ⟨m,hm,fs⟩ := (space s).mp hs
    obtain ⟨p,hp,tag⟩ := tagged_exists C low high tail hw ob succ hm fs
    exact ⟨p,hp,tag,fun q tg => Z.1.eq_of_same_members p q (fun a => (tag a).trans (tg a).symm)⟩
  have nz {x X : M.Domain} (hx : M.mem x X) : x ≠ X :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) X (eq ▸ hx)
  refine ⟨F, dmap_of_order_l (tail.poset C) (fun s hs _ => ?_) (fun s p sp => ?_)
    (fun s x y sx sy => fn.1.2 s x y sx sy) (fun s s' p p' sp sp' => ?_)
    (fun p hp _ => ?_), gr⟩
  · obtain ⟨p,_,sp⟩ := fn.2.2 s hs
    exact ⟨p,sp⟩
  · have hs := fn.input_mem_of_pairMember sp
    have hp := fn.output_mem_of_pairMember sp
    exact ⟨⟨hs,nz hs⟩,hp,nz hp⟩
  · obtain ⟨hs,hsp⟩ := (gr s p).mp sp
    obtain ⟨hs',hsp'⟩ := (gr s' p').mp sp'
    have hp := fn.output_mem_of_pairMember sp
    have hp' := fn.output_mem_of_pairMember sp'
    obtain ⟨_,_,fs'⟩ := (space s').mp hs'
    exact ⟨fun e => (ord s s').mpr ⟨hs,hs',tagged_reflect C hsp' hsp fs'.1.1
        ((tail.order p p').mp e).2.2⟩,
      fun e => (tail.order p p').mpr ⟨hp,hp',tagged_mono hsp' hsp ((ord s s').mp e).2.2⟩⟩
  · obtain ⟨v,vk⟩ := inh
    obtain ⟨m,s,t,hm,fs,ht,tag,sub⟩ := complete_last C low high tail hw ob succ vk hp
    exact ⟨s,t,(gr s t).mpr ⟨(space s).mpr ⟨m,hm,fs⟩,tag⟩,(tail.order t p).mpr ⟨ht,hp,sub⟩⟩

end UltimateL.Intro.WeakCollapse.OrdinaryTailProof
