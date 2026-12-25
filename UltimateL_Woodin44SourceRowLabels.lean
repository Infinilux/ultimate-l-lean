import UltimateL_Woodin44GlobalRowChart
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
/-! Apply the disjoint-union collapse to the real digit prefixes and
canonical negative-section height rows of an actual ordinal tree.
The comparison height ordinal in the chart is not used as a label. -/
namespace UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate RealPrefix / realPrefix_m (w Q h s) in M using I,Z.1 :=
  ⟪∃ n ∈ w, Fn0_d(n,Q,h) ∧ Formula.satisfies_isLeftFunctionProjection_iff(s,h,n,w)⟫

include Z in
theorem real_prefix_unique {w Q h s t : M.Domain} (a : RealPrefix Z w Q h s)
    (b : RealPrefix Z w Q h t) : s=t := by
  obtain ⟨_,_,_,sl⟩ := a
  obtain ⟨_,_,_,tl⟩ := b
  exact sl.1.1.1.eq_of_pairMember_iff Z.1 tl.1.1.1 (fun i d => (sl.2 i d).trans (tl.2 i d).symm)

include Z in
private theorem real_prefix_at {w κ Q h n : M.Domain} (qn : M.IsCartesianProduct I Q w κ)
    (nw : M.mem n w) (hf : M.IsSetFunctionFromTo I h n Q) : ∃ s, RealPrefix Z w Q h s := by
  have total (i) (hv : M.mem i n) : ∃ a, ∃ u b, Rd_entry_d i u h ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u a b := by
    obtain ⟨u,uq,iu⟩ := hf.2.2 i hv
    obtain ⟨a,aw,b,_,ab⟩ := (qn u).mp uq
    exact ⟨a,u,b,iu,ab⟩
  have unique {i a b} (x : ∃ u d, Rd_entry_d i u h ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u a d)
      (y : ∃ u d, Rd_entry_d i u h ∧ (kp_pair_l (ZF.modelsKP Z)).Codes u b d) : a=b := by
    obtain ⟨u,d,iu,ud⟩ := x
    obtain ⟨u',d',iu',ud'⟩ := y
    obtain rfl := hf.1.2 _ _ _ iu iu'
    exact (kpair_injective_l M ud ud').1
  obtainₛ (point) s,sf,read := ⟪i ∈ n ↦ a ∈ w | ∃ u b, rd_entry0_sat_l(i,u,h) ∧ kpair0_sat_l(u,a,b)⟫ using I
  case value =>
    intro i hi
    obtain ⟨u,uq,iu⟩ := hf.2.2 i hi
    obtain ⟨a,aw,b,_,ab⟩ := (qn u).mp uq
    exact ⟨a,aw,⟨u,b,iu,ab⟩,fun _ q => unique ⟨u,b,iu,ab⟩ q⟩
  refine ⟨s,n,nw,fn0_of_function_l K hf,sf,fun i a => (read i a).trans ?_⟩
  exact ⟨And.right,fun z => ⟨z.elim (fun _ v => v.elim (fun _ e => hf.input_mem_of_pairMember e.1)),z⟩⟩

set_option maxHeartbeats 1500000 in
theorem prefix_table {w κ Q K₀ Space : M.Domain} (prod : M.IsCartesianProduct I Q w κ)
    (words : Fseq_space_d I w Q Space) (sub : M.MemberSubset K₀ Space) :
    ∃ S Col, M.IsSetFunctionFromTo I Col K₀ S ∧
      ∀ h s, Rd_entry_d h s Col ↔ M.mem h K₀ ∧ RealPrefix Z w Q h s := by
  have total h (hk : M.mem h K₀) : ∃ s, RealPrefix Z w Q h s := by
    obtain ⟨n,nw,fn⟩ := (words h).mp (sub h hk)
    exact real_prefix_at Z prod nw fn
  obtainₛ S,rng,Col,cf,read := ⟪h ∈ K₀ ↦ s | RealPrefix(w,Q,h,s)⟫ using I
  case unique => exact fun _ _ _ _ a b => real_prefix_unique Z a b
  exact ⟨S,Col,cf,read⟩

set_predicate RowKey / rowKey_m (Col Tbl h k) in M :=
  ⟪∃ s L, rd_entry0_sat_l(h,s,Col) ∧ rd_entry0_sat_l(h,L,Tbl) ∧ kpair0_sat_l(k,s,L)⟫

include Z in
private theorem row_key_tables {Dom Rows S Tbl Col : M.Domain} (r : M.IsSetFunctionFromTo I Tbl Dom Rows)
    (c : M.IsSetFunctionFromTo I Col Dom S) :
    ∃ P Keys, M.IsSetFunctionFromTo I Keys Dom P ∧
      ∀ h k, Rd_entry_d h k Keys ↔ M.mem h Dom ∧ RowKey (M:=M) Col Tbl h k := by
  have total h (hd : M.mem h Dom) : ∃ k, RowKey (M:=M) Col Tbl h k := by
    obtain ⟨s,_,hs⟩ := c.2.2 h hd
    obtain ⟨L,_,hL⟩ := r.2.2 h hd
    obtain ⟨k,pair⟩ := I.total s L
    exact ⟨k,s,L,hs,hL,pair⟩
  obtainₛ P,rng,Keys,fn,read := ⟪h ∈ Dom ↦ k | RowKey(Col,Tbl,h,k)⟫ using I
  case unique =>
    rintro h _ k l ⟨s,L,hs,hL,p⟩ ⟨s',L',hs',hL',p'⟩
    obtain rfl := c.1.2 _ _ _ hs hs'
    obtain rfl := r.1.2 _ _ _ hL hL'
    exact kpair_unique_l M Z.1 p p'
  exact ⟨P,Keys,fn,read⟩

/-- The literal ordinal used by the compiler: each least original node
code represents one (real prefix, entire rank row) pair. Heights are
computed only among least codes having the same first coordinate. -/
def ActualRowOrdinal (Dom j Col Tbl α : M.Domain) : Prop :=
  ∃ j' Keys V D F,
    (∀ h c, Rd_entry_d h c j' ↔ M.mem h Dom ∧ Rd_entry_d h c j) ∧
    (∀ h k, Rd_entry_d h k Keys ↔ M.mem h Dom ∧ RowKey (M:=M) Col Tbl h k) ∧
    (∀ c, M.mem c V ↔ ∃ k, First (M:=M) Dom j' Keys k c) ∧
    (∀ a b, Rd_entry_d a b D ↔ M.mem a V ∧ M.mem b V ∧ (M.mem a b ∧ SameColumn (M:=M) j' Col a b)) ∧
    Wr_d I V D F ∧ M.IsSetFunctionFromTo I F V α ∧ M.IsSetSurjectiveOnto I F V α

set_option maxHeartbeats 2500000 in
theorem label_real_prefix_rows {w κ Q Space K₀ Rows Tbl j γ : M.Domain}
    (pair : M.IsCartesianProduct I Q w κ) (words : Fseq_space_d I w Q Space)
    (sub : M.MemberSubset K₀ Space) (hc : M.IsOrdinal γ) (code : M.IsSetInjectionFromTo I j Space γ)
    (rows : M.IsSetFunctionFromTo I Tbl K₀ Rows) :
    ∃ S Col α Lab, M.IsSetFunctionFromTo I Col K₀ S ∧
      (∀ h s, Rd_entry_d h s Col ↔ M.mem h K₀ ∧ RealPrefix Z w Q h s) ∧ M.IsOrdinal α ∧
      ActualRowOrdinal Z K₀ j Col Tbl α ∧ M.IsSetFunctionFromTo I Lab K₀ α ∧ M.IsSetSurjectiveOnto I Lab K₀ α ∧
      ∀ h t a b L L' s, Rd_entry_d h s Col → Rd_entry_d t s Col → Rd_entry_d h a Lab →
        Rd_entry_d t b Lab → Rd_entry_d h L Tbl → Rd_entry_d t L' Tbl → (a=b ↔ L=L') := by
  obtain ⟨S,Col,cf,cp⟩ := prefix_table Z pair words sub
  obtain ⟨KeySet,Keys,kf,kr⟩ := row_key_tables Z rows cf
  have total h (hk : M.mem h K₀) : ∃ c, Rd_entry_d h c j := by
    obtain ⟨c,_,e⟩ := code.1.2.2 h (sub h hk)
    exact ⟨c,e⟩
  have unique {h a b} (ha : Rd_entry_d h a j) (hb : Rd_entry_d h b j) : a=b := code.1.1.2 h a b ha hb
  obtainₛ (point) j',jf,je := ⟪h ∈ K₀ ↦ c ∈ γ | rd_entry0_sat_l(h,c,j)⟫ using I
  case bound => exact fun _ _ _ hc => code.1.output_mem_of_pairMember hc
  have inj : M.IsSetInjectionFromTo I j' K₀ γ :=
    ⟨jf,fun h t a ha ta => code.2 h t a ((je h a).mp ha).2 ((je t a).mp ta).2⟩
  have tag h t k a b (hk : Rd_entry_d h k Keys) (tk : Rd_entry_d t k Keys)
      (ha : Rd_entry_d h a Col) (tb : Rd_entry_d t b Col) : a=b := by
    obtain ⟨_,s,L,hs,_,sp⟩ := (kr h k).mp hk
    obtain ⟨_,v,X,tv,_,vp⟩ := (kr t k).mp tk
    exact (cf.1.2 _ _ _ ha hs).trans (((kpair_injective_l M sp vp).1).trans (cf.1.2 _ _ _ tv tb))
  obtain ⟨V,D,α,F,Lab,_,vc,de,wr,ord,f,fn,onto,le,same⟩ := all_prefix_chart Z hc (fun _ => id) inj kf cf tag
  have fo : M.IsSetSurjectiveOnto I F V α := by
    intro a aα
    obtain ⟨h,_,ha⟩ := onto a aα
    obtain ⟨_,_,c,_,_,ca⟩ := (le h a).mp ha
    exact ⟨c,f.input_mem_of_pairMember ca,ca⟩
  refine ⟨S,Col,α,Lab,cf,cp,ord,⟨j',Keys,V,D,F,je,kr,vc,de,wr,f,fo⟩,fn,onto,?_⟩
  intro h t a b L L' s hs ts ha tb hL tL
  obtain ⟨k,_,hk⟩ := kf.2.2 h (rows.input_mem_of_pairMember hL)
  obtain ⟨k',_,tk'⟩ := kf.2.2 t (rows.input_mem_of_pairMember tL)
  obtain ⟨_,u,D,hu,hD,kp⟩ := (kr h k).mp hk
  obtain ⟨_,v,D',tv,tD,kp'⟩ := (kr t k').mp tk'
  obtain rfl := cf.1.2 _ _ _ hu hs
  obtain rfl := cf.1.2 _ _ _ tv ts
  obtain rfl := rows.1.2 _ _ _ hD hL
  obtain rfl := rows.1.2 _ _ _ tD tL
  apply (same h t a b k k' _ hs ts ha tb hk tk').trans
  exact ⟨fun e => (kpair_injective_l M kp (e.symm ▸ kp')).2, fun e => kpair_unique_l M Z.1 kp (e.symm ▸ kp')⟩

#print axioms label_real_prefix_rows
end UltimateL.Woodin44.SectionProfiles
