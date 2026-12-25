import UltimateL_WoodinSTAtomLaw

/-! Generic-code readouts may admit junk elements in the order and the
digit graph. Restrict both to the actual arities before passing them
to the game. The complete read laws are preserved. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w X G F pc bc oc hc P I Q B τ W : M.Domain}

set_predicate GhSTTriples / ghSTTriples_m (T) in M :=
  ⟪∀ t ∈ T, ∃ p n m u, kpair0_sat_l(u,n,m) ∧ kpair0_sat_l(t,p,u)⟫

include Z in
private theorem triple_inclusion {T : M.Domain} (h : GhSTTriples (M:=M) τ)
    (read : ∀ p n m, GhLarsonNamePair τ p n m → GhLarsonNamePair T p n m) :
    M.MemberSubset τ T := by
  intro t ht
  obtain ⟨p,n,m,u,uv,tp⟩ := h t ht
  obtain ⟨v,vu,r,pr,rT⟩ := read p n m ⟨u,uv,t,tp,ht⟩
  obtain rfl := J.unique uv vu
  exact J.unique pr tp ▸ rT

set_option maxHeartbeats 3000000 in
set_predicate GhSTDecode / ghSTDecode_m (w X G F pc bc oc hc P Q B τ) in M :=
  ⟪GhSTPairOnly(Q) ∧ GhSTPairOnly(B) ∧ GhSTTriples(τ) ∧
    (∀ p, p ∈ P ↔ p ∈ X ∧ GhSliceGlobalRel(G,pc,p,p)) ∧
    (∀ p q, rd_entry0_sat_l(p,q,Q) ↔ p ∈ X ∧ q ∈ X ∧ GhSliceGlobalRel(G,oc,p,q)) ∧
    (∀ i C, rd_entry0_sat_l(i,C,B) ↔ (i ∈ X ∧ GhSliceGlobalRel(G,bc,i,i)) ∧ GhLarsonAtomHitRow(G,X,hc,i,C)) ∧
    (∀ p n m, GhLarsonNamePair(τ,p,n,m) ↔ p ∈ X ∧ n ∈ w ∧ m ∈ w ∧
      ∃ k ∈ w, GhLarsonDigitLabel(F,n,m,k) ∧ GhSliceGlobalRel(G,k,p,p))⟫

include Z in
theorem gh_st_clean_decode (w X G F pc bc oc hc : M.Domain) :
    ∃ P I Q B τ W, GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W ∧
      GhSTDecode (M:=M) w X G F pc bc oc hc P Q B τ := by
  obtain ⟨P,I,Q,B,τ,W,code⟩ := gh_larson_decode_atoms Z w X G F pc bc oc hc
  obtainₛ Q',order := ⟪t ∈ Q | ∃ i j, kpair0_sat_l(t,i,j)⟫
  obtainₛ τ',cut := ⟪t ∈ τ | ∃ p n m u, kpair0_sat_l(u,n,m) ∧ kpair0_sat_l(t,p,u)⟫
  have strict : ∀ p q, Rd_entry_d p q Q' ↔ Rd_entry_d p q Q := by
    intro p q
    constructor
    · rintro ⟨t,tp,tq⟩
      exact ⟨t,tp,((order t).mp tq).1⟩
    rintro ⟨t,tp,tq⟩
    exact ⟨t,tp,(order t).mpr ⟨tq,p,q,tp⟩⟩
  have read : ∀ p n m, GhLarsonNamePair τ' p n m ↔ GhLarsonNamePair τ p n m := by
    intro p n m
    constructor
    · rintro ⟨u,uv,t,tp,tt⟩
      exact ⟨u,uv,t,tp,((cut t).mp tt).1⟩
    rintro ⟨u,uv,t,tp,tt⟩
    exact ⟨u,uv,t,tp,(cut t).mpr ⟨tt,p,n,m,u,uv,tp⟩⟩
  have data : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q' B τ' W :=
    ⟨code.conditions,code.indices,fun i j => (strict i j).trans (code.order i j),code.dense,code.row,
      fun p i j => (read p i j).trans (code.digit p i j)⟩
  exact ⟨P,I,Q',B,τ',W,data,fun t tq => ((order t).mp tq).2,
    (fn0_function_l K code.dense).1.1,fun t ht => ((cut t).mp ht).2,data.conditions,data.order,
    fun i C => (code.row i C).trans (and_congr (code.indices i) Iff.rfl),data.digit⟩

include Z in
theorem gh_st_decode_unique {G' P' Q' B' τ' : M.Domain}
    (pcw : M.mem pc w) (bcw : M.mem bc w) (ocw : M.mem oc w) (hcw : M.mem hc w)
    (h : GhSTDecode (M:=M) w X G F pc bc oc hc P Q B τ)
    (g : GhSTDecode (M:=M) w X G' F pc bc oc hc P' Q' B' τ')
    (atom : ∀ k, M.mem k w → ∀ x, M.mem x X → ∀ y, M.mem y X →
      (GhSliceGlobalRel (M:=M) G k x y ↔ GhSliceGlobalRel (M:=M) G' k x y)) :
    P=P' ∧ Q=Q' ∧ B=B' ∧ τ=τ' := by
  obtain ⟨qp,bp,tp,cond,ord,row,dig⟩ := h
  obtain ⟨qp',bp',tp',cond',ord',row',dig'⟩ := g
  refine ⟨Z.1.eq_of_same_members _ _ ?_,gh_st_entry_ext Z qp qp' ?_,gh_st_entry_ext Z bp bp' ?_,?_⟩
  · intro x
    exact (cond x).trans ((and_congr_right (fun hx => atom pc pcw x hx x hx)).trans (cond' x).symm)
  · intro p q
    exact (ord p q).trans ((and_congr_right (fun hp => and_congr_right
      (fun hq => atom oc ocw p hp q hq))).trans (ord' p q).symm)
  · intro i C
    refine (row i C).trans (Iff.trans ?_ (row' i C).symm)
    simp only [and_assoc]
    refine and_congr_right fun hi => and_congr (atom bc bcw i hi i hi) ?_
    exact forall_congr' fun p => iff_congr Iff.rfl
      (and_congr_right fun hp => atom hc hcw i hi p hp)
  have same p n m : GhLarsonNamePair τ p n m ↔ GhLarsonNamePair τ' p n m := by
    refine (dig p n m).trans (Iff.trans ?_ (dig' p n m).symm)
    refine and_congr_right fun hp => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact exists_congr fun k => and_congr_right fun kw =>
      and_congr Iff.rfl (atom k kw p hp p hp)
  have f := triple_inclusion Z tp (fun p n m => (same p n m).mp)
  have b := triple_inclusion Z tp' (fun p n m => (same p n m).mpr)
  exact Z.1.eq_of_same_members _ _ fun x => ⟨f x,b x⟩

#print axioms gh_st_clean_decode
#print axioms gh_st_decode_unique
end UltimateL.Intro.RankMarker
