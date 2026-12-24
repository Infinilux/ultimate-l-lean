import YesMetaZFC.SetTheory.Card.FiniteChoice
import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHOrdinalGraph
import UltimateL_WoodinHCPackedAnchor
import UltimateL_WoodinHCNameForward
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

/- A parameter of the form (a finite word of ordinals, one real)
has a real code through a *partial* graph reading the ordinals below b.
There is no selection of representatives for the whole quotient. -/
set_predicate GhOrdinalPack / ghOrdinalPack_m (w f g R b G e z p r) in M :=
  ⟪∃ h ∈ R, ∃ u ∈ R, ∃ c ∈ R, ∃ n ∈ w, GhCodePair(w,f,g,h,r,z) ∧
    GhCodePair(w,f,g,u,c,h) ∧ rd_entry0_sat_l(e,n,u) ∧ Fn0_d(n,b,p) ∧
    ∀ i ∈ n, ∃ v ∈ R, ∃ a ∈ b, GhPackedRow(w,f,g,c,i,v) ∧
      rd_entry0_sat_l(v,a,G) ∧ rd_entry0_sat_l(i,a,p)⟫

theorem gh_ordinal_pair_delta {n} (w f g x y c : Term n) :
    (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

theorem gh_ordinal_pack_delta {n} (w f g R b G e z p r : Term n) :
    (ghOrdinalPack_m w f g R b G e z p r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (gh_ordinal_pair_delta ..) (.conj (gh_ordinal_pair_delta ..)
      (.conj (rd_entry0_delta_l ..) (.conj (fn0_delta_l ..)
        (.forallMem _ (.existsMem _ (.existsMem _ (.conj (ghPackedRow_delta ..)
          (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))))))

variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (read : GhPrefixReads (M:=M) R F G b) (rr : M.mem r R)

include real idx onto read rr in
set_option maxHeartbeats 1300000 in
theorem gh_ordinal_pack_exists (ew : M.mem e w) (sub : M.MemberSubset b η)
    (nw : M.mem n w) (pf : M.IsSetFunctionFromTo J p n b) :
    ∃ z, M.mem z R ∧ GhOrdinalPack (M:=M) w f g R b G e z p r := by
  obtainₛ V,un := ⟪n ∪ R⟫
  obtainₛ A,_rel,pairs := ⟪i,v ∈ V | ∃ a ∈ b, rd_entry0_sat_l(i,a,p) ∧ rd_entry0_sat_l(v,a,G)⟫ using J
  obtain ⟨Y,yf,pick⟩ := ZF.finite_choice_l J Z real.1 nw (R:=A) (Y:=R) (by
    intro i il
    obtain ⟨a,ab,ia⟩ := pf.2.2 i il
    obtain ⟨v,vr,va⟩ := onto a (sub a ab)
    exact ⟨v,vr,(pairs i v).mpr ⟨(un i).mpr (.inl il),(un v).mpr (.inr vr),a,ab,ia,
      (read a ab v vr).mpr va⟩⟩)
  obtainₛ (point) C,cf,law := ⟪i ∈ w ↦ v ∈ R |
    (i ∈ n ∧ rd_entry0_sat_l(i,v,Y)) ∨ (¬ i ∈ n ∧ v = r)⟫ using J
  case value =>
    intro i _
    by_cases il : M.mem i n
    · obtain ⟨v,vr,iv⟩ := yf.2.2 i il
      refine ⟨v,vr,.inl ⟨il,iv⟩,?_⟩
      rintro t (⟨_,it⟩|⟨ni,_⟩)
      · exact yf.1.2 i _ _ iv it
      · exact (ni il).elim
    · refine ⟨r,rr,.inr ⟨il,rfl⟩,?_⟩
      rintro t (⟨it,_⟩|⟨_,eq⟩)
      · exact (il it).elim
      · exact eq.symm
  obtain ⟨c,cr,chart⟩ := gh_encode_packed_chart Z real idx cf
  obtain ⟨u,uf,tag⟩ := ZF.exists_constantFunction Z J (source:=w) nw
  obtain ⟨h,hp⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K uf)
    (fn0_of_function_l K ((real.2 c).mp cr))
  obtain ⟨z,zp⟩ := gh_codePair_exists Z real.1 idx hp.1 (fn0_of_function_l K ((real.2 r).mp rr))
  refine ⟨z,(real.2 z).mpr (fn0_function_l K zp.1),h,(real.2 h).mpr (fn0_function_l K hp.1),
    u,(real.2 u).mpr uf,c,cr,n,nw,zp,hp,(tag e n).mpr ⟨ew,rfl⟩,fn0_of_function_l K pf,?_⟩
  intro i il
  obtain ⟨v,vr,iv⟩ := yf.2.2 i il
  have iw := (real.1.isOrdinal K).transitive n nw i il
  obtain ⟨t,it,tY⟩ := iv
  obtain ⟨a,ab,ia,va⟩ := ((pairs i v).mp ⟨t,it,pick t tY⟩).2.2
  exact ⟨v,vr,a,ab,((chart i v).mp ((law i v).mpr ⟨iw,.inl ⟨il,t,it,tY⟩⟩)).2,va,ia⟩

include real idx fn read rr in
theorem gh_ordinal_pack_unique {s : M.Domain} (sr : M.mem s R)
    (left : GhOrdinalPack (M:=M) w f g R b G e z p r)
    (right : GhOrdinalPack (M:=M) w f g R b G e z q s) : p = q ∧ r = s := by
  have raw t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨h,hr,u,ur,c,cr,n,_,zp,hp,en,pf,pv⟩ := left
  obtain ⟨h',hr',u',ur',c',cr',n',_,zp',hp',en',qf,qv⟩ := right
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (raw h hr) (raw r rr) (raw h' hr') (raw s sr) zp zp'
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (raw u ur) (raw c cr) (raw u' ur') (raw c' cr') hp hp'
  obtain rfl := ((real.2 u).mp ur).1.2 e _ _ en en'
  refine ⟨(fn0_function_l K pf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K qf).1.1 ?_,rfl⟩
  intro i d
  by_cases il : M.mem i n
  · obtain ⟨v,vr,a,ab,row,va,ia⟩ := pv i il
    obtain ⟨v',vr',a',ab',row',va',ia'⟩ := qv i il
    obtain rfl := gh_packed_row_unique Z row row'
    obtain rfl := fn.1.2 v _ _ ((read a ab v vr).mp va) ((read a' ab' v vr).mp va')
    exact ⟨fun id => (fn0_function_l K pf).1.2 i _ _ ia id ▸ ia',
      fun id => (fn0_function_l K qf).1.2 i _ _ ia' id ▸ ia⟩
  · exact ⟨fun id => (il (pf.bound_l id).1).elim,fun id => (il (qf.bound_l id).1).elim⟩

#print axioms gh_ordinal_pack_exists
#print axioms gh_ordinal_pack_unique
end UltimateL.Intro.RankMarker
