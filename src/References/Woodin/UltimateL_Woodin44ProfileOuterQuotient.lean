import UltimateL_Woodin44ActualProfileNames
import UltimateL_Woodin44NativeClassQuotient
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType

/-! No bound on the old word code. The complete valid-name kernel and
one invalid class give an actual wellorder of the *outer* quotient.
The assertion is false in this form for an arbitrary refinement. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMatchesNamedKey / ghMatchesNamedKey_m (Names a b) in M :=
  ⟪(∃ v, rd_entry0_sat_l(a,v,Names) ∧ rd_entry0_sat_l(b,v,Names)) ∨
    ((∀ v, ¬ rd_entry0_sat_l(a,v,Names)) ∧ ∀ v, ¬ rd_entry0_sat_l(b,v,Names))⟫

set_predicate GhRealizedClassCode / ghRealizedClassCode_m (R q S γ j Names Col Tbl i C) in M using Z.1 :=
  ⟪∃ a ∈ R, rd_entry0_sat_l(a,C,q) ∧
     ((Formula.satisfies_extensionalEq_iff_eq(i,γ) ∧ (∀ v, ¬ rd_entry0_sat_l(a,v,Names))) ∨
       ∃ v h, rd_entry0_sat_l(a,v,Names) ∧ h ∈ S ∧
        GhProfileNodeKey(Col,Tbl,h,v) ∧ rd_entry0_sat_l(h,i,j))⟫

theorem gh_actual_profile_outer_order {R Q H S γ j Col Tbl P Rows Names : M.Domain}
    (equiv : Qt_equiv_d R Q) (go : M.IsOrdinal γ)
    (word : M.IsSetInjectionFromTo J j H γ) (sub : M.MemberSubset S H)
    (col : M.IsSetFunctionFromTo J Col S P) (tbl : M.IsSetFunctionFromTo J Tbl S Rows)
    (hit : ∀ a v, Rd_entry_d a v Names → ∃ h, M.mem h S ∧ GhProfileNodeKey Col Tbl h v)
    (matchLaw : ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b Q ↔ GhMatchesNamedKey (M:=M) Names a b)) :
    ∃ q C O, Qt_map_d R Q q C ∧ M.IsSetCodedWellOrder J O C := by
  obtain ⟨q,C,qm⟩ := qt_map_exists_kp_l K R Q
  obtain ⟨δ,δs⟩ := KP.exists_successor K γ
  have δo := KP.successor_isOrdinal K go δs
  obtainₛ idn,idf := ⟪idₛ(δ)⟫ using J
  obtainₛ U,un := ⟪δ ∪ C⟫
  obtainₛ F,_rel,rd := ⟪i,c ∈ U | i ∈ δ ∧ c ∈ C ∧ GhRealizedClassCode(R,q,S,γ,j,Names,Col,Tbl,i,c)⟫ using J
  have read i c : Rd_entry_d i c F ↔ M.mem i δ ∧ M.mem c C ∧
      GhRealizedClassCode (M:=M) R q S γ j Names Col Tbl i c := by
    refine (rd i c).trans ⟨fun h => h.2.2,fun h => ⟨(un i).mpr (.inl h.1),(un c).mpr (.inr h.2.1),h⟩⟩
  have cover c (cc : M.mem c C) : ∃ i, M.mem i δ ∧ Rd_entry_d i c F := by
    obtain ⟨a,ac⟩ := (qm.range c).mp cc
    have ar := (qm.classes a c).mp ac |>.1
    by_cases valid : ∃ v, Rd_entry_d a v Names
    · obtain ⟨v,av⟩ := valid
      obtain ⟨h,hs,key⟩ := hit a v av
      obtain ⟨i,ig,hi⟩ := word.1.2.2 h (sub h hs)
      have iδ := (δs i).mpr (.inl ig)
      exact ⟨i,iδ,(read i c).mpr ⟨iδ,cc,a,ar,ac,.inr ⟨v,h,av,hs,key,hi⟩⟩⟩
    · exact ⟨γ,δs.predecessor_mem,(read γ c).mpr
        ⟨δs.predecessor_mem,cc,a,ar,ac,.inl ⟨rfl,fun v av => valid ⟨v,av⟩⟩⟩⟩
  have diff i (zero : i=γ) {h : M.Domain} (old : Rd_entry_d h i j) : False :=
    KP.mem_irrefl_d K γ (zero ▸ word.1.output_mem_of_pairMember old)
  have fine i i' c d k (ik : Rd_entry_d i k idn) (i'k : Rd_entry_d i' k idn)
      (ic : Rd_entry_d i c F) (i'd : Rd_entry_d i' d F) : c=d := by
    obtain rfl : i=i' := idf.1.2 i i' k ik i'k
    obtain ⟨_,_,a,ar,ac,u⟩ := (read i c).mp ic
    obtain ⟨_,_,b,br,bd,v⟩ := (read i d).mp i'd
    apply (qm.kernel_l Z.1 equiv ac bd).mpr
    apply (matchLaw a b ar br).mpr
    rcases u with ⟨z,nu⟩|⟨t,h,at',_,hh,hi⟩ <;> rcases v with ⟨z',nv⟩|⟨t',h',bt',_,hh',hi'⟩
    · exact .inr ⟨nu,nv⟩
    · exact (diff i z hi').elim
    · exact (diff i z' hi).elim
    · obtain rfl := word.2 h h' i hi hi'
      obtain ⟨s,r,hs,hr,k⟩ := hh
      obtain ⟨s',r',hs',hr',k'⟩ := hh'
      obtain rfl := col.1.2 h s s' hs hs'
      obtain rfl := tbl.1.2 h r r' hr hr'
      obtain rfl := kpair_unique_l M Z.1 k k'
      exact .inl ⟨t,at',bt'⟩
  obtain ⟨f,fi,_⟩ := gh_profile_first_number_map Z δo idf.1.1 cover fine
  obtain ⟨O,_,_,wo,_⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J δo (fun _ => id : M.MemberSubset δ δ)
  obtain ⟨V,well⟩ := gh_profile_pull_wellorder Z fi wo
  exact ⟨q,C,V,qm,well⟩

#print axioms gh_actual_profile_outer_order
end UltimateL.Intro.RankMarker
