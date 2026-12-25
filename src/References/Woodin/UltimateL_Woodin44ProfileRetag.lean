import UltimateL_Woodin44ActualProfileTree

/-! Item ②-3: retag every realized (digit prefix, exact height row)
by the least native Q-class number of a real naming that key.
No order-preservation of the old row numbers is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal Pmax
open UltimateL.Woodin44.SectionProfiles
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhProfileNodeKey / ghProfileNodeKey_m (Col Tbl p v) in M using Z.1 :=
  ⟪∃ s row, rd_entry0_sat_l(p,s,Col) ∧ rd_entry0_sat_l(p,row,Tbl) ∧ kpair0_sat_l(v,s,row)⟫

/-- The actual least class number among *all* names of this one key. -/
set_predicate GhProfileFirstNumber / ghProfileFirstNumber_m (R Names Number p i) in M using Z.1 :=
  ⟪(∃ a ∈ R, rd_entry0_sat_l(a,p,Names) ∧ rd_entry0_sat_l(a,i,Number)) ∧
    ∀ j ∈ i, ¬ ∃ a ∈ R, rd_entry0_sat_l(a,p,Names) ∧ rd_entry0_sat_l(a,j,Number)⟫

/-- Set-level representative-free least-number map. Here `Number`
has already been obtained from the native quotient, and `Names`
is the relation of valid real codes to realized profile keys. -/
theorem gh_profile_first_number_map {R D β Names Number : M.Domain}
    (ord : M.IsOrdinal β) (num : M.IsSetFunctionFromTo J Number R β)
    (coverage : ∀ p, M.mem p D → ∃ a, M.mem a R ∧ Rd_entry_d a p Names)
    (fine : ∀ a b p q i, Rd_entry_d a i Number → Rd_entry_d b i Number →
      Rd_entry_d a p Names → Rd_entry_d b q Names → p=q) :
    ∃ F, M.IsSetInjectionFromTo J F D β ∧
      ∀ p i, Rd_entry_d p i F ↔ M.mem p D ∧ GhProfileFirstNumber R Names Number p i := by
  obtainₛ (point) F,fn,read := ⟪p ∈ D ↦ i ∈ β | GhProfileFirstNumber(R,Names,Number,p,i)⟫ using J
  case value =>
    intro p pd
    obtainₛ S,spec := ⟪i ∈ β | ∃ a ∈ R, rd_entry0_sat_l(a,p,Names) ∧ rd_entry0_sat_l(a,i,Number)⟫
    obtain ⟨a,ar,ap⟩ := coverage p pd
    obtain ⟨i,ib,ai⟩ := num.2.2 a ar
    obtain ⟨m,ms,min⟩ := KP.mem_minimal_exists_d K ⟨i,(spec i).mpr ⟨ib,a,ar,ap,ai⟩⟩
    obtain ⟨mb,hit⟩ := (spec m).mp ms
    have least j jm jhit := min j ((spec j).mpr ⟨ord.transitive m mb j jm,jhit⟩) jm
    refine ⟨m,mb,⟨hit,least⟩,?_⟩
    rintro j ⟨jh,jm⟩
    obtain ⟨b,_,_,bj⟩ := (id jh)
    rcases ord.compare_eq_l Z.1 mb (num.output_mem_of_pairMember bj) with eq|mj|jm'
    · exact eq
    · exact (jm m mj hit).elim
    · exact (least j jm' jh).elim
  refine ⟨F,⟨fn,?_⟩,read⟩
  intro p q i pi qi
  obtain ⟨_,⟨a,_,ap,ai⟩,_⟩ := (read p i).mp pi
  obtain ⟨_,⟨b,_,bq,bi⟩,_⟩ := (read q i).mp qi
  exact fine a b p q i ai bi ap bq

/-- The actual label graph on old nodes, describing decoding as well
as the canonical least-number assignment. The quantified keys are
the native pairs of a finite digit prefix and the exact whole row. -/
def GhProfileRetagged (T R β Col Tbl Names Number Lab : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J Lab T β ∧
  (∀ p s row i, Rd_entry_d p s Col → Rd_entry_d p row Tbl → Rd_entry_d p i Lab →
    ∃ key, KPair_d M key s row ∧ GhProfileFirstNumber R Names Number key i) ∧
  ∀ p q s r t i j, Rd_entry_d p s Col → Rd_entry_d q s Col →
    Rd_entry_d p r Tbl → Rd_entry_d q t Tbl → Rd_entry_d p i Lab →
    Rd_entry_d q j Lab → (i=j ↔ r=t)

/-- Construct the actual replacement label table. The names need
only be a covering relation on valid codes; no uniform choice of
a real naming any class is assumed or made. -/
theorem gh_profile_retag_exact {T R S Rows β Col Tbl Names Number : M.Domain}
    (col : M.IsSetFunctionFromTo J Col T S) (tbl : M.IsSetFunctionFromTo J Tbl T Rows)
    (ord : M.IsOrdinal β) (num : M.IsSetFunctionFromTo J Number R β)
    (coverage : ∀ p key, M.mem p T → GhProfileNodeKey Col Tbl p key →
      ∃ a, M.mem a R ∧ Rd_entry_d a key Names)
    (fine : ∀ a b v v' i, Rd_entry_d a i Number → Rd_entry_d b i Number →
      Rd_entry_d a v Names → Rd_entry_d b v' Names → v=v') :
    ∃ Lab, GhProfileRetagged Z T R β Col Tbl Names Number Lab := by
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct Z J S Rows
  obtainₛ D, dd := ⟪v ∈ P | ∃ p ∈ T, GhProfileNodeKey(Col,Tbl,p,v)⟫
  have each (p : M.Domain) (pt : M.mem p T) : ∃ v, M.mem v D ∧ GhProfileNodeKey Col Tbl p v := by
    obtain ⟨s,ss,ps⟩ := col.2.2 p pt
    obtain ⟨r,rs,pr⟩ := tbl.2.2 p pt
    obtain ⟨v,vsr⟩ := (J).total s r
    have h : GhProfileNodeKey Col Tbl p v := ⟨s,r,ps,pr,vsr⟩
    exact ⟨v,(dd v).mpr ⟨(pp v).mpr ⟨s,ss,r,rs,vsr⟩,p,pt,h⟩,h⟩
  have one {p u v : M.Domain} (h : GhProfileNodeKey Col Tbl p u)
      (k : GhProfileNodeKey Col Tbl p v) : u=v := by
    obtain ⟨s,r,ps,pr,usr⟩ := h
    obtain ⟨t,r',pt,pr',vtr⟩ := k
    obtain rfl : s=t := col.1.2 p s t ps pt
    obtain rfl : r=r' := tbl.1.2 p r r' pr pr'
    exact kpair_unique_l M Z.1 usr vtr
  obtainₛ (point) Key,kf,kRead := ⟪p ∈ T ↦ v ∈ D | GhProfileNodeKey(Col,Tbl,p,v)⟫ using J
  case bound =>
    intro p v pt h
    obtain ⟨u,ud,hu⟩ := each p pt
    exact (one hu h) ▸ ud
  have all v (vd : M.mem v D) : ∃ a, M.mem a R ∧ Rd_entry_d a v Names := by
    obtain ⟨_,p,pt,pv⟩ := (dd v).mp vd
    exact coverage p v pt pv
  obtain ⟨F,fi,fr⟩ := gh_profile_first_number_map Z ord num all fine
  obtainₛ Lab,lf,read := ⟪F ∘ Key⟫ via kf,fi.1
  refine ⟨Lab,lf,?_ ,?_⟩
  · intro p s row i ps pr pi
    obtain ⟨_,v,pv,vi⟩ := (read p i).mp pi
    obtain ⟨s',row',ps',pr',vk⟩ := ((kRead p v).mp pv).2
    obtain rfl : s=s' := col.1.2 _ _ _ ps ps'
    obtain rfl : row=row' := tbl.1.2 _ _ _ pr pr'
    exact ⟨v,vk,((fr v i).mp vi).2⟩
  · intro p q s r t i j ps qs pr qt pi qj
    obtain ⟨_,v,pv,vi⟩ := (read p i).mp pi
    obtain ⟨_,v',qv',v'j⟩ := (read q j).mp qj
    obtain ⟨s',r',ps',pr',vsr⟩ := ((kRead p v).mp pv).2
    obtain ⟨t',t'',qt',qt'',v'tt⟩ := ((kRead q v').mp qv').2
    obtain rfl : s=s' := col.1.2 _ _ _ ps ps'
    obtain rfl : s=t' := col.1.2 _ _ _ qs qt'
    obtain rfl : r=r' := tbl.1.2 _ _ _ pr pr'
    obtain rfl : t=t'' := tbl.1.2 _ _ _ qt qt''
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have vEq := fi.2 v v' j (e ▸ vi) v'j
      exact (kpair_injective_l M vsr (vEq.symm ▸ v'tt)).2
    · have vEq := kpair_unique_l M Z.1 vsr (e.symm ▸ v'tt)
      exact fi.1.1.2 v i j vi (vEq.symm ▸ v'j)

/-- Rebuild the very same prefix/adjacent-rank tests with the new
labels. Positive runs are taken from the same source branches;
the hit set and every actual source height row are unchanged. -/
theorem gh_profile_small_tree_from_numbers {w κ Q H T R B j α β Names Number : M.Domain}
    (real : Baire_d J w R) (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H) (tree : Tree_d H T)
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B))
    (width : GhActualProfileWidth Z w Q T R B j α)
    (ord : M.IsOrdinal β) (num : M.IsSetFunctionFromTo J Number R β)
    (coverage : ∀ Y V P Rows Tbl S Col,
      Cm_d R B Y → M.IsSetFunctionFromTo J P Y V →
      (∀ y G, Rd_entry_d y G P ↔ M.mem y Y ∧ SectionHeight Z w Q T y G) →
      M.IsSetFunctionFromTo J Tbl T Rows →
      (∀ p row, Rd_entry_d p row Tbl ↔ M.mem p T ∧ ProfileRow Z Y P p row) →
      M.IsSetFunctionFromTo J Col T S →
      (∀ p s, Rd_entry_d p s Col ↔ M.mem p T ∧ RealPrefix Z w Q p s) →
        ∀ p v, M.mem p T → GhProfileNodeKey Col Tbl p v →
          ∃ a, M.mem a R ∧ Rd_entry_d a v Names)
    (fine : ∀ a b p q i, Rd_entry_d a i Number → Rd_entry_d b i Number →
      Rd_entry_d a p Names → Rd_entry_d b q Names → p=q) :
    ∃ Col Tbl Lab Q' H' T', GhProfileRetagged Z T R β Col Tbl Names Number Lab ∧
      M.IsCartesianProduct J Q' w β ∧ Fseq_space_d J w Q' H' ∧ Tree_d H' T' ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q' H' T' x ↔ M.mem x B) := by
  obtain ⟨Y,V,P,Rows,Tbl,S,Col,ny,pf,ht,tbl,rt,col,ct,_⟩ := width
  obtain ⟨Lab,lab,first,exactRow⟩ := gh_profile_retag_exact Z col tbl ord num
    (coverage Y V P Rows Tbl S Col ny pf ht tbl rt col ct) fine
  obtain ⟨C,η,F,ff,law⟩ := gh_rank_profile_source_tables Z real ny space tree col
    (fun p s pt pr => (ct p s).mpr ⟨pt,pr⟩) lab tbl pf
    (fun y G yG => ((ht y G).mp yG).2)
    (fun p row pr => ((rt p row).mp pr).2)
    (fun p q s a u v ps qs pa qa pu qv => (exactRow p q s u v a a ps qs pu qv pa qa).mp rfl)
  obtain ⟨Q',H',T',p',f',t',proj⟩ := gh_rank_profile_tree_from_source Z real pair space
    (fun x xr xb => (old x (fn0_of_function_l K ((real.2 x).mp xr))).mpr xb) lab ff law
  exact ⟨Col,Tbl,Lab,Q',H',T',⟨lab,first,exactRow⟩,p',f',t',proj⟩

#print axioms gh_profile_first_number_map
#print axioms gh_profile_retag_exact
#print axioms gh_profile_small_tree_from_numbers
end UltimateL.Intro.RankMarker
