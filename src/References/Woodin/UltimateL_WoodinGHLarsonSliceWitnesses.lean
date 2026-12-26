import UltimateL_WoodinGHLarsonRestrictFilter

/-! The closure operations for a particular ambient filter really are
sets of the model. All choices use the least usable ordinal address. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonOrdinalChoice / ghLarsonOrdinalChoice_m (D R u p) in M :=
  ⟪p ∈ D ∧ rd_entry0_sat_l(u,p,R) ∧ ∀ q ∈ p, ¬ rd_entry0_sat_l(u,q,R)⟫

include Z in
theorem gh_larson_least_ordinal_graph {D R A : M.Domain} (ord : M.IsOrdinal D)
    (exists' : ∀ u, M.mem u A → ∃ p, M.mem p D ∧ Rd_entry_d u p R) :
    ∃ C, Fn0_d A D C ∧ ∀ u p, Rd_entry_d u p C ↔ M.mem u A ∧ GhLarsonOrdinalChoice D R u p := by
  obtainₛ (point) C,cf,read := ⟪u ∈ A ↦ p ∈ D | GhLarsonOrdinalChoice(D,R,u,p)⟫ using J
  case value =>
    intro u ua
    obtainₛ W,ww := ⟪p ∈ D | rd_entry0_sat_l(u,p,R)⟫ using J
    obtain ⟨p,pd,up⟩ := exists' u ua
    obtain ⟨q,qw,least⟩ := KP.mem_minimal_exists_d K ⟨p,(ww p).mpr ⟨pd,up⟩⟩
    obtain ⟨qd,uq⟩ := (ww q).mp qw
    refine ⟨q,qd,⟨qd,uq,fun t tq ut => least t ((ww t).mpr
      ⟨ord.transitive q qd t tq,ut⟩) tq⟩,?_⟩
    intro t ht
    rcases ord.compare_eq_l Z.1 qd ht.1 with eq|qt|tq
    · exact eq
    · exact (ht.2.2 q qt uq).elim
    · exact (least t ((ww t).mpr ⟨ht.1,ht.2.1⟩) tq).elim
  exact ⟨C,fn0_of_function_l K cf,read⟩


include Z in
theorem gh_larson_totalize_ordinal_response {A D G R b : M.Domain}
    (ord : M.IsOrdinal D) (gd : M.MemberSubset G D) (bg : M.mem b G) :
    ∃ C, Fn0_d A D C ∧ (∀ u t, Rd_entry_d u t C → M.mem t G) ∧
      ∀ u t, Rd_entry_d u t C → (∃ s, M.mem s G ∧ Rd_entry_d u s R) → Rd_entry_d u t R := by
  classical
  obtainₛ Aprod,prod := ⟪A × G⟫ using J
  obtainₛ W,ww := ⟪z ∈ Aprod | ∃ u ∈ A, ∃ p ∈ G, kpair0_sat_l(z,u,p) ∧
    (rd_entry0_sat_l(u,p,R) ∨ ((¬ ∃ a ∈ G, rd_entry0_sat_l(u,a,R)) ∧
      (∀ k, k ∈ p ↔ k ∈ b)))⟫ using J
  have read u p : Rd_entry_d u p W ↔ M.mem u A ∧ M.mem p G ∧
      (Rd_entry_d u p R ∨ ((¬ ∃ a, M.mem a G ∧ Rd_entry_d u a R) ∧ p=b)) := by
    constructor
    · rintro ⟨z,uz,zw⟩
      obtain ⟨_,v,va,q,qg,vz,choose⟩ := (ww z).mp zw
      obtain ⟨rfl,rfl⟩ := J.injective uz vz
      exact ⟨va,qg,choose.imp id (fun h => ⟨h.1,Z.1.eq_of_same_members p b h.2⟩)⟩
    · rintro ⟨ua,pg,choose⟩
      obtain ⟨z,uz⟩ := J.total u p
      exact ⟨z,uz,(ww z).mpr ⟨(prod z).mpr ⟨u,ua,p,pg,uz⟩,u,ua,p,pg,uz,choose.imp id (fun h => ⟨h.1,fun k => congrArg (M.mem k) h.2 |>.to_iff⟩)⟩⟩
  obtain ⟨C,cf,least⟩ := gh_larson_least_ordinal_graph Z ord (A:=A) (R:=W) (fun u ua => by
    by_cases h : ∃ s, M.mem s G ∧ Rd_entry_d u s R
    · obtain ⟨s,sg,rs⟩ := h
      exact ⟨s,gd s sg,(read u s).mpr ⟨ua,sg,.inl rs⟩⟩
    · exact ⟨b,gd b bg,(read u b).mpr ⟨ua,bg,.inr ⟨h,rfl⟩⟩⟩)
  have choice u t (ut : Rd_entry_d u t C) := (read u t).mp (((least u t).mp ut).2.2.1)
  exact ⟨C,cf,fun u t ut => (choice u t ut).2.1,
    fun u t ut h => (choice u t ut).2.2.resolve_right (fun bad => bad.1 h)⟩

include Z in
theorem gh_larson_filter_operation_graphs {w D P Q B τ G x : M.Domain}
    (ord : M.IsOrdinal D) (g : GhLarsonFilterOn P Q B D G)
    (v : GhLarsonValueOn w τ G x) (xf : Fn0_d w w x) (bf : M.IsSetFunction J B) :
    ∃ b DD C R F,
      M.mem b G ∧ M.IsCartesianProduct J DD D D ∧
      Fn0_d DD D C ∧ Fn0_d D D R ∧ Fn0_d w D F ∧
      (∀ p q u r, J.Codes u p q → Rd_entry_d u r C → M.mem p G → M.mem q G →
        M.mem r G ∧ Rd_entry_d r p Q ∧ Rd_entry_d r q Q) ∧
      (∀ i A r, Rd_entry_d i A B → Rd_entry_d i r R → M.mem r G ∧ M.mem r A) ∧
      ∀ i a r, Rd_entry_d i a x → Rd_entry_d i r F → M.mem r G ∧ GhLarsonNamePair τ r i a := by
  obtain ⟨b,bg⟩ := g.2.2.1
  obtainₛ DD,dd := ⟪D × D⟫ using J
  obtainₛ DG,dg := ⟪DD × G⟫ using J
  obtainₛ WG,wg := ⟪w × G⟫ using J
  obtainₛ IG,ig := ⟪D × G⟫ using J
  obtainₛ CP,cp := ⟪z ∈ DG | ∃ u ∈ DD, ∃ r ∈ G, kpair0_sat_l(z,u,r) ∧
    ∃ p ∈ G, ∃ q ∈ G, kpair0_sat_l(u,p,q) ∧ rd_entry0_sat_l(r,p,Q) ∧ rd_entry0_sat_l(r,q,Q)⟫ using J
  obtainₛ RP,rp := ⟪z ∈ IG | ∃ i ∈ D, ∃ r ∈ G, kpair0_sat_l(z,i,r) ∧
    ∀ A, rd_entry0_sat_l(i,A,B) → r ∈ A⟫ using J
  obtainₛ FP,fp := ⟪z ∈ WG | ∃ i ∈ w, ∃ r ∈ G, kpair0_sat_l(z,i,r) ∧
    ∀ a, rd_entry0_sat_l(i,a,x) → GhLarsonNamePair(τ,r,i,a)⟫ using J
  obtain ⟨C,cf,cg,cres⟩ := gh_larson_totalize_ordinal_response Z (A:=DD) (R:=CP) ord g.2.1 bg
  obtain ⟨R,rf,rg,rres⟩ := gh_larson_totalize_ordinal_response Z (A:=D) (R:=RP) ord g.2.1 bg
  obtain ⟨F,ff,fg,fres⟩ := gh_larson_totalize_ordinal_response Z (A:=w) (R:=FP) ord g.2.1 bg
  refine ⟨b,DD,C,R,F,bg,dd,cf,rf,ff,?_,?_,?_⟩
  · intro p q u r hu ur pg qg
    have ud := cf.bound_l ur
    obtain ⟨t,tg,tp,tq⟩ := g.2.2.2.2.1 p pg q qg
    obtain ⟨z,zt⟩ := J.total u t
    have zw := (cp z).mpr ⟨(dg z).mpr ⟨u,ud.1,t,tg,zt⟩,u,ud.1,t,tg,zt,p,pg,q,qg,hu,tp,tq⟩
    obtain ⟨z',zr,zrw⟩ := cres u r ur ⟨t,tg,z,zt,zw⟩
    obtain ⟨_,u',_,r',_,zu,p',_,q',_,hu',ar,br⟩ := (cp z').mp zrw
    obtain ⟨rfl,rfl⟩ := J.injective zr zu
    obtain ⟨rfl,rfl⟩ := J.injective hu hu'
    exact ⟨cg u r ur,ar,br⟩
  · intro i A r iA ir
    have id := (rf.bound_l ir).1
    obtain ⟨t,tg,tA⟩ := g.2.2.2.2.2 i id A iA
    obtain ⟨z,zt⟩ := J.total i t
    have zw := (rp z).mpr ⟨(ig z).mpr ⟨i,id,t,tg,zt⟩,i,id,t,tg,zt,
      fun A' iA' => (bf.2 i A A' iA iA') ▸ tA⟩
    obtain ⟨z',zr,zrw⟩ := rres i r ir ⟨t,tg,z,zt,zw⟩
    obtain ⟨_,i',_,r',_,zr',hit⟩ := (rp z').mp zrw
    obtain ⟨rfl,rfl⟩ := J.injective zr zr'
    exact ⟨rg i r ir,hit A iA⟩
  · intro i a r ia ir
    have iw := (ff.bound_l ir).1
    obtain ⟨_,t,tg,ta⟩ := (v i a).mp ia
    obtain ⟨z,zt⟩ := J.total i t
    have zw := (fp z).mpr ⟨(wg z).mpr ⟨i,iw,t,tg,zt⟩,i,iw,t,tg,zt,
      fun a' ia' => ((fn0_function_l K xf).1.2 i a a' ia ia') ▸ ta⟩
    obtain ⟨z',zr,zrw⟩ := fres i r ir ⟨t,tg,z,zt,zw⟩
    obtain ⟨_,i',_,r',_,zr',hit⟩ := (fp z').mp zrw
    obtain ⟨rfl,rfl⟩ := J.injective zr zr'
    exact ⟨fg i r ir,hit a ia⟩

#print axioms gh_larson_least_ordinal_graph
#print axioms gh_larson_totalize_ordinal_response
#print axioms gh_larson_filter_operation_graphs
end UltimateL.Intro.RankMarker
