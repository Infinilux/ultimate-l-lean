import UltimateL_WoodinGHInfinitaryCompression

/-! Absolute ordinal coding of the relations on vertices and finite
words. The external universe need not satisfy choice. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

def GhAllOrd (A : M.Domain) : Prop := ∀ i, M.mem i A → M.IsOrdinal i

include Z in
theorem gh_field_bound {A : M.Domain} (h : GhAllOrd (M:=M) A) :
    ∃ τ, M.IsOrdinal τ ∧ M.MemberSubset A τ := by
  obtainₛ U,un := ⟪{A}⟫
  obtain ⟨τ,ot,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) U
  exact ⟨τ,ot,fun i ia => bound A ((un A).mpr rfl) i ia (h i ia)⟩

variable (word : Bool) in
set_predicate GhAddr / ghAddr_m (w a i) in M using I, Z.1 :=
  ⟪if word then oc_seq_sat_l(w,a,i) else Formula.satisfies_extensionalEq_iff_eq(a,i)⟫

def GhAddrDomain (word : Bool) (w A : M.Domain) : Prop :=
  if word then Fseq_space_d I w w A else M.IsOrdinal A

variable (l r : Bool) in
set_predicate GhEdgeNumber / ghEdgeNumber_m (w p j) in M using Z, Z.1, I :=
  ⟪∃ a b u v, kpair0_sat_l(p,a,b) ∧ GhAddr[l] (w,a,u) ∧ GhAddr[r] (w,b,v) ∧ oc_pair_sat_l(u,v,j)⟫

variable (l r : Bool) in
set_predicate GhEdgeRead / ghEdgeRead_m (w A B C H) in M using Z, Z.1, I :=
  ⟪∀ p, p ∈ H ↔ (∃ a ∈ A, ∃ b ∈ B, kpair0_sat_l(p,a,b)) ∧ ∃ j ∈ C, GhEdgeNumber[l,r] (w,p,j)⟫

variable {l r : Bool} {w A B C H : M.Domain}

private theorem addr_ex (hw : M.IsOmega w) (ty : GhAddrDomain Z l w A) {a} (aa : M.mem a A) :
    ∃ i, GhAddr Z l w a i ∧ M.IsOrdinal i := by
  cases l
  · exact ⟨a,rfl,(show M.IsOrdinal A from ty).mem aa⟩
  · obtain ⟨n,nw,f⟩ := (show Fseq_space_d I w w A from ty) a |>.mp aa
    obtain ⟨c,hc⟩ := oc_seq_exists_l I Z nw (show M.IsOrdinalValuedSequence I a n from
      ⟨⟨hw.members_areOrdinals K n nw,f.1,f.2.1⟩,fun _ _ _ iy => (hw.isOrdinal K).mem (f.output_mem_of_pairMember iy)⟩)
    exact ⟨c,hc,oc_seq_ordinal_l I Z hc⟩

private theorem addr_un {a i j : M.Domain} (h : GhAddr Z l w a i) (g : GhAddr Z l w a j) : i=j := by
  cases l
  · exact (show a=i from h).symm.trans g
  · exact oc_seq_unique_l I Z h g

private theorem addr_inj (hw : M.IsOmega w) {a b i} (h : GhAddr Z l w a i) (g : GhAddr Z l w b i) : a=b := by
  cases l
  · exact (show a=i from h).trans (show b=i from g).symm
  · exact oc_seq_injective_l I Z hw h g

private theorem addr_up {v a i : N.Domain} (hw : N.IsOmega v) (h : GhAddr W l v a i) :
    GhAddr Z l (e.map v) (e.map a) (e.map i) := by
  cases l
  · exact congrArg e.map (show a=i from h)
  · exact oc_seq_image_l W Z e.map e.inj e.full hw h

private theorem edge_up {v p j : N.Domain} (hw : N.IsOmega v) (h : GhEdgeNumber W l r v p j) :
    GhEdgeNumber Z l r (e.map v) (e.map p) (e.map j) := by
  obtain ⟨a,b,u,t,ab,au,bt,ut⟩ := h
  exact ⟨_,_,_,_,image_kpair_l e.map e.full ab,addr_up Z W e hw au,addr_up Z W e hw bt,
    oc_pair_image_l W Z e.map e.inj e.full ut⟩

private theorem edge_inj (hw : M.IsOmega w) {p q j}
    (h : GhEdgeNumber Z l r w p j) (k : GhEdgeNumber Z l r w q j) : p=q := by
  obtain ⟨a,b,u,v,ab,au,bv,uv⟩ := h
  obtain ⟨c,d,s,t,cd,cs,dt,st⟩ := k
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z uv st
  obtain rfl := addr_inj Z hw au cs
  obtain rfl := addr_inj Z hw bv dt
  exact I.unique ab cd

private theorem edge_un {p i j} (h : GhEdgeNumber Z l r w p i) (k : GhEdgeNumber Z l r w p j) : i=j := by
  obtain ⟨a,b,u,v,ab,au,bv,uv⟩ := h
  obtain ⟨c,d,s,t,cd,cs,dt,st⟩ := k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab cd
  obtain rfl := addr_un Z au cs
  obtain rfl := addr_un Z bv dt
  exact oc_pair_unique_l I Z uv st

private theorem edge_ex (hw : M.IsOmega w) (la : GhAddrDomain Z l w A) (rb : GhAddrDomain Z r w B)
    {p a b} (aa : M.mem a A) (bb : M.mem b B) (pr : KPair_d M p a b) :
    ∃ j, GhEdgeNumber Z l r w p j := by
  obtain ⟨u,au,ou⟩ := addr_ex Z hw la aa
  obtain ⟨v,bv,ov⟩ := addr_ex Z hw rb bb
  obtain ⟨j,uv⟩ := oc_pair_exists_l I Z ou ov
  exact ⟨j,a,b,u,v,pr,au,bv,uv⟩

def GhEdgeSpec (l r : Bool) (w A B C H : M.Domain) : Prop :=
  (∀ p, M.mem p H → ∃ a, M.mem a A ∧ ∃ b, M.mem b B ∧ KPair_d M p a b) ∧
    ∀ j, M.mem j C ↔ ∃ p, M.mem p H ∧ GhEdgeNumber Z l r w p j

theorem gh_field_encode (hw : M.IsOmega w) (la : GhAddrDomain Z l w A) (rb : GhAddrDomain Z r w B)
    (sub : ∀ p, M.mem p H → ∃ a, M.mem a A ∧ ∃ b, M.mem b B ∧ KPair_d M p a b) :
    ∃ C, GhAllOrd (M:=M) C ∧ GhEdgeSpec Z l r w A B C H := by
  obtainₛ C,law,g,_gf,_gr := ⟪p ∈ H ↦ j | GhEdgeNumber[l,r] (w,p,j)⟫ using I
  case total =>
    intro p ph
    obtain ⟨_,aa,_,bb,pr⟩ := sub p ph
    exact edge_ex Z hw la rb aa bb pr
  case unique => exact fun _ _ _ _ h k => edge_un Z h k
  refine ⟨C,?_,sub,law⟩
  intro j jc
  obtain ⟨_,_,_,_,_,_,_,_,_,uv⟩ := (law j).mp jc
  exact (oc_pair_types_l I Z uv).2.2

theorem gh_field_decode {v a b c : N.Domain} (hw : N.IsOmega v)
    (la : GhAddrDomain W l v a) (rb : GhAddrDomain W r v b)
    (spec : GhEdgeSpec Z l r (e.map v) (e.map a) (e.map b) (e.map c) H) :
    ∃ h, e.map h=H ∧ GhEdgeRead W l r v a b c h := by
  obtainₛ P,pp := ⟪a × b⟫ using J
  obtainₛ h,cut := ⟪p ∈ P | ∃ j ∈ c, GhEdgeNumber[l,r] (v,p,j)⟫
  refine ⟨h,?_,fun p => (cut p).trans (and_congr (pp p) Iff.rfl)⟩
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro ph
    obtain ⟨t,th,rfl⟩ := (e.full h p).mp ph
    obtain ⟨_,j,jc,tj⟩ := (cut t).mp th
    obtain ⟨s,sh,sj⟩ := (spec.2 _).mp (e.mem.mpr jc)
    exact edge_inj Z hw' sj (edge_up Z W e hw tj) ▸ sh
  · intro ph
    obtain ⟨x,xa,y,yb,pr⟩ := spec.1 p ph
    obtain ⟨i,ia,rfl⟩ := (e.full a x).mp xa
    obtain ⟨k,kb,rfl⟩ := (e.full b y).mp yb
    obtain ⟨t,tk⟩ := J.total i k
    obtain rfl := I.unique pr (image_kpair_l e.map e.full tk)
    obtain ⟨j,tj⟩ := edge_ex W hw la rb ia kb tk
    exact e.mem.mpr ((cut t).mpr ⟨(pp t).mpr ⟨i,ia,k,kb,tk⟩,j,
      e.mem.mp ((spec.2 _).mpr ⟨_,ph,edge_up Z W e hw tj⟩),tj⟩)

theorem gh_field_unique {D : M.Domain} (a : GhEdgeRead Z l r w A B C H)
    (b : GhEdgeRead Z l r w A B C D) : H=D :=
  Z.1.eq_of_same_members _ _ fun p => (a p).trans (b p).symm

#print axioms gh_field_decode
end UltimateL.Intro.RankMarker
