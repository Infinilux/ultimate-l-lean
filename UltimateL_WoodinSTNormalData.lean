import UltimateL_WoodinSTTightPacket
import UltimateL_WoodinGHLarsonNativeLowExact

/-! The normalized literal/circuit diagram can be chosen uniformly.
Discard malformed non-pair elements before comparing graphs; equality
of the entry relations alone does not imply equality of the sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w S T H L F a b c d U E A B : M.Domain}

set_predicate GhSTPairOnly / ghSTPairOnly_m (X) in M :=
  ⟪∀ v ∈ X, ∃ x y, kpair0_sat_l(v,x,y)⟫

include Z in
theorem gh_st_entry_ext {X Y : M.Domain} (h : GhSTPairOnly (M:=M) X) (g : GhSTPairOnly (M:=M) Y)
    (eq : ∀ i j, Rd_entry_d i j X ↔ Rd_entry_d i j Y) : X=Y := by
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro tx
    obtain ⟨i,j,p⟩ := h t tx
    obtain ⟨u,q,uy⟩ := (eq i j).mp ⟨t,p,tx⟩
    exact J.unique q p ▸ uy
  intro ty
  obtain ⟨i,j,p⟩ := g t ty
  obtain ⟨u,q,ux⟩ := (eq i j).mpr ⟨t,p,ty⟩
  exact J.unique q p ▸ ux

set_option maxHeartbeats 2400000 in
set_predicate GhSTNorm / ghSTNorm_m (w S T H L F a b c d U E A B) in M using Z, Z.1, J :=
  ⟪(∀ p, p ∈ U ↔ (∃ x ∈ T, GhLarsonNormOld(a,b,c,x,p)) ∨ (∃ s ∈ S, GhLarsonNormLiteral(w,d,s,p))) ∧
   (∀ p q, rd_entry0_sat_l(p,q,E) ↔ p ∈ U ∧ q ∈ U ∧ GhLarsonNormEdge(w,S,T,H,L,F,a,b,c,d,p,q)) ∧
   (∀ p, p ∈ A ↔ ∃ x ∈ T, oc_pair_sat_l(c,x,p)) ∧
   (∀ p s, rd_entry0_sat_l(p,s,B) ↔ s ∈ S ∧ GhLarsonNormLiteral(w,d,s,p)) ∧
   GhSTPairOnly(B) ∧ GhSTPairOnly(E)⟫

theorem gh_st_norm_unique {U' E' A' B' : M.Domain}
    (h : GhSTNorm Z w S T H L F a b c d U E A B)
    (k : GhSTNorm Z w S T H L F a b c d U' E' A' B') :
    U=U' ∧ E=E' ∧ A=A' ∧ B=B' := by
  obtain ⟨u,e,n,f,bp,ep⟩ := h
  obtain ⟨u',e',n',f',bp',ep'⟩ := k
  have eq : U=U' := Z.1.eq_of_same_members _ _ fun p => (u p).trans (u' p).symm
  subst U'
  exact ⟨rfl,gh_st_entry_ext Z ep ep' (fun i j => (e i j).trans (e' i j).symm),
    Z.1.eq_of_same_members _ _ (fun i => (n i).trans (n' i).symm),
    gh_st_entry_ext Z bp bp' (fun i j => (f i j).trans (f' i j).symm)⟩

theorem gh_st_tighten_norm (h : GhLarsonNormGraph Z w S T H L F a b c d U E A B) :
    ∃ G, GhLarsonNormGraph Z w S T H L F a b c d U G A B ∧ GhSTPairOnly (M:=M) G := by
  obtainₛ G,cut := ⟪t ∈ E | ∃ i j, kpair0_sat_l(t,i,j)⟫
  refine ⟨G,⟨h.nodes,?_,h.negative,h.literal,h.literalPairs⟩,fun t tg => ((cut t).mp tg).2⟩
  intro i j
  refine Iff.trans ?_ (h.edge i j)
  constructor
  · rintro ⟨t,p,tg⟩
    exact ⟨t,p,((cut t).mp tg).1⟩
  rintro ⟨t,p,te⟩
  exact ⟨t,p,(cut t).mpr ⟨te,i,j,p⟩⟩

set_option maxHeartbeats 2500000 in
theorem gh_st_norm_in_seed {P A₀ : M.Domain}
    (hw : M.IsOmega w) (base : Seed (M:=M) P P A₀)
    (ord : M.IsOrdinal T) (words : Fseq_space_d J w w S)
    (fields : La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F)
    (aw : M.mem a w) (bw : M.mem b w) (cw : M.mem c w) (dw : M.mem d w) :
    ∃ U E A B, GhSTNorm Z w S T H L F a b c d U E A B ∧
      La_d A₀ U ∧ La_d A₀ E ∧ La_d A₀ A ∧ La_d A₀ B := by
  let N := relativeModel Z A₀
  let W := la_model_zf_l A₀ Z base.transitive
  let K₀ := ZF.modelsKP W
  let J₀ := kp_pair_l K₀
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z base.transitive).inj,(la_inner_l Z base.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A₀ (ZF.models_kpi_l Z) base.transitive (hw.isOrdinal K)⟩
  let T₀ : N.Domain := ⟨T,la_ordinal_l A₀ (ZF.models_kpi_l Z) base.transitive ord⟩
  let H₀ : N.Domain := ⟨H,fields.1⟩
  let L₀ : N.Domain := ⟨L,fields.2.1⟩
  let F₀ : N.Domain := ⟨F,fields.2.2⟩
  have wo : N.IsOmega w₀ := la_omega_l A₀ Z base.transitive hw
  have od : N.IsOrdinal T₀ := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr ord
  obtain ⟨S₀,sp⟩ := ZF.fseq_space_exists_l J₀ W wo w₀
  have im := image_fseq_l W Z e.map e.inj e.full wo hw sp
  have seqEq : e.map S₀ = S := Z.1.eq_of_same_members _ _ fun s => (im s).trans (words s).symm
  obtain ⟨a₀,an,rfl⟩ := (e.full w₀ a).mp aw
  obtain ⟨b₀,bn,rfl⟩ := (e.full w₀ b).mp bw
  obtain ⟨c₀,cn,rfl⟩ := (e.full w₀ c).mp cw
  obtain ⟨d₀,dn,rfl⟩ := (e.full w₀ d).mp dw
  have so : N.MemberSubset T₀ T₀ := fun _ => id
  have ww := wo.isOrdinal K₀
  obtain ⟨U,E,A,B,_,_,_,g⟩ := gh_larson_norm_graph_exists W (H:=H₀) (L:=L₀) (F:=F₀)
    wo sp od so (ww.mem an) (ww.mem bn) (ww.mem cn) (ww.mem dn)
  obtain ⟨G,g',only⟩ := gh_st_tighten_norm W g
  have wide := gh_larson_norm_graph_full_image Z W e wo sp od so
    (ww.mem an) (ww.mem bn) (ww.mem cn) (ww.mem dn) g'
  have pure : GhSTPairOnly (M:=M) (e.map G) := by
    intro t tg
    obtain ⟨v,vg,rfl⟩ := (e.full G t).mp tg
    obtain ⟨i,j,p⟩ := only v vg
    exact ⟨_,_,image_kpair_l e.map e.full p⟩
  have norm : GhSTNorm Z (e.map w₀) (e.map S₀) (e.map T₀) (e.map H₀) (e.map L₀) (e.map F₀)
      (e.map a₀) (e.map b₀) (e.map c₀) (e.map d₀) (e.map U) (e.map G) (e.map A) (e.map B) :=
    ⟨wide.nodes,wide.edge,wide.negative,wide.literal,wide.literalPairs,pure⟩
  exact ⟨U.val,G.val,A.val,B.val,seqEq ▸ norm,U.property,G.property,A.property,B.property⟩

#print axioms gh_st_norm_unique
#print axioms gh_st_norm_in_seed
end UltimateL.Intro.RankMarker
