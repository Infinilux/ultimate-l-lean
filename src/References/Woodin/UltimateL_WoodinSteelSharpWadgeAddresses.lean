import UltimateL_WoodinSteelSharpRankLabels
/-! Native canonical addresses for every member of an ordinal sequence of
real sets, across all Wadge ranks at once, without a simultaneous choice of
representatives or of Wadge reductions. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SharpFirstClass / sharpFirstClass_m (κ F G ξ S) in M using I,Z.1 :=
  ⟪∀ i, i ∈ S ↔ i ∈ κ ∧ ∃ A, SharpFirstIndex(F,i,A) ∧ rd_entry0_sat_l(A,ξ,G)⟫

set_predicate SharpAddress / sharpAddress_m (κ F G A ξ q) in M using I,Z.1 :=
  ⟪∃ S τ e i, SharpFirstClass(κ,F,G,ξ,S) ∧ Or_subset_rank_d(S,τ,e) ∧ i ∈ S ∧
          SharpFirstIndex(F,i,A) ∧ rd_entry0_sat_l(i,q,e)⟫

include Z in
private theorem first_index_unique {κ i j F A : M.Domain} (ok : M.IsOrdinal κ)
    (ik : M.mem i κ) (jk : M.mem j κ) (p : SharpFirstIndex (M:=M) F i A)
    (q : SharpFirstIndex (M:=M) F j A) : i=j := by
  rcases ok.compare_eq_l Z.1 ik jk with eq|ij|ji
  · exact eq
  · exact (q.2 _ ij p.1).elim
  · exact (p.2 _ ji q.1).elim

set_option maxHeartbeats 3300000 in
theorem wadge_address_exists {w R θ κ Q G F ξ A i : M.Domain}
    (real : Baire_d I w R) (th : Theta I R θ) (ok : M.IsOrdinal κ)
    (rw : RankedWadge (D:=M) w R Q θ G) (fn : M.IsSetFunctionFromTo I F κ Q)
    (ai : Rd_entry_d i A F) (ax : Rd_entry_d A ξ G) :
    ∃ j, M.mem j θ ∧ SharpAddress Z κ F G A ξ j := by
  obtainₛ S,first := ⟪t ∈ κ | ∃ X, SharpFirstIndex(F,t,X) ∧ rd_entry0_sat_l(X,ξ,G)⟫
  have sK t h := ((first t).mp h).1
  have inj t (ts : M.mem t S) u (us : M.mem u S) X (tx : Rd_entry_d t X F) (ux : Rd_entry_d u X F) : t=u := by
    obtain ⟨tk,Y,ty,_⟩ := (first t).mp ts
    obtain ⟨uk,V,uv,_⟩ := (first u).mp us
    obtain rfl := fn.1.2 _ _ _ tx ty.1
    obtain rfl := fn.1.2 _ _ _ ux uv.1
    exact first_index_unique Z ok tk uk ty uv
  have xt := (fn0_function_l K rw.2.2.1).output_mem_of_pairMember ax
  obtain ⟨η,et,xe⟩ := (gh_theta_limit Z real th).2.2 ξ xt
  obtain ⟨B,bq,br⟩ := rw.2.2.2.1 η et
  have less t (ts : M.mem t S) X (tx : Rd_entry_d t X F) : Reduces (M:=M) w R X B := by
    obtain ⟨_,Y,ty,yx⟩ := (first t).mp ts
    obtain rfl := fn.1.2 _ _ _ ty.1 tx
    exact ((rw.2.2.2.2 Y (fn.output_mem_of_pairMember tx) B bq ξ xt η et yx br).mpr xe).1
  obtain ⟨τ,e,tt,ord⟩ := wellordered_wadge_slice Z real th ok sK fn rw.1 inj less
  obtainₛ T,hit := ⟪j ∈ κ | rd_entry0_sat_l(j,A,F)⟫
  obtain ⟨t,tT,min⟩ := KP.mem_minimal_exists_d K ⟨i,(hit i).mpr ⟨fn.input_mem_of_pairMember ai,ai⟩⟩
  obtain ⟨tk,ta⟩ := (hit t).mp tT
  have p : SharpFirstIndex (M:=M) F t A := ⟨ta,fun j jt ja => min j ((hit j).mpr ⟨ok.transitive _ tk _ jt,ja⟩) jt⟩
  have ts := (first t).mpr ⟨tk,A,p,ax⟩
  obtain ⟨j,jt,tj⟩ := ord.2.1.1.1.2.2 t ts
  exact ⟨j,th.1.transitive _ tt _ jt,S,τ,e,t,first,ord,ts,p,tj⟩

theorem wadge_address_eq {κ F G A B ξ j k : M.Domain} (ok : M.IsOrdinal κ)
    {Q : M.Domain} (fn : M.IsSetFunctionFromTo I F κ Q)
    (x : SharpAddress Z κ F G A ξ j) (y : SharpAddress Z κ F G B ξ k) : A=B ↔ j=k := by
  obtain ⟨S,τ,e,i,s,se,si,ia,ij⟩ := x
  obtain ⟨T,σ,f,t,t0,tf,tt,tb,tk⟩ := y
  obtain rfl := Z.1.eq_of_same_members S T (fun i => (s i).trans (t0 i).symm)
  have sub a h := ((s a).mp h).1
  have cut a : M.mem a S ↔ M.mem a S ∧ M.mem a κ := ⟨fun h => ⟨h,sub _ h⟩,And.left⟩
  obtain ⟨r,_,tr⟩ := se.2.1.1.1.2.2 t tt
  obtain rfl := or_subset_rank_restrict_l I Z ok cut se tf tr tk
  constructor
  · intro eq
    subst B
    obtain rfl := first_index_unique Z ok (sub i si) (sub t tt) ia tb
    exact se.2.1.1.1.1.2 _ _ _ ij tr
  · intro eq
    subst j
    obtain rfl := se.2.1.1.2 _ _ _ ij tr
    exact fn.1.2 _ _ _ ia.1 tb.1

set_option maxHeartbeats 3300000 in
theorem wellordered_real_set_addresses {w R θ κ Q G F : M.Domain}
    (real : Baire_d I w R) (th : Theta I R θ) (ok : M.IsOrdinal κ)
    (rw : RankedWadge (D:=M) w R Q θ G) (fn : M.IsSetFunctionFromTo I F κ Q) :
    ∃ P V, M.IsCartesianProduct I P θ θ ∧ M.IsSetFunctionFromTo I V κ P ∧
      ∀ {i j A B p q}, Rd_entry_d i A F → Rd_entry_d j B F → Rd_entry_d i p V → Rd_entry_d j q V → (p=q ↔ A=B) := by
  obtainₛ P,hP := ⟪θ × θ⟫ using I
  obtainₛ (point) V,vf,read := ⟪i ∈ κ ↦ p ∈ P | ∃ A ξ j, rd_entry0_sat_l(i,A,F) ∧ rd_entry0_sat_l(A,ξ,G) ∧
    SharpAddress(κ,F,G,A,ξ,j) ∧ kpair0_sat_l(p,ξ,j)⟫ using I
  case value =>
    intro i ik
    obtain ⟨A,aq,ia⟩ := fn.2.2 i ik
    obtain ⟨ξ,xt,ax⟩ := (fn0_function_l K rw.2.2.1).2.2 A aq
    obtain ⟨j,jt,jh⟩ := wadge_address_exists Z real th ok rw fn ia ax
    obtain ⟨p,pa⟩ := I.total ξ j
    refine ⟨p,(hP p).mpr ⟨ξ,xt,j,jt,pa⟩,⟨A,ξ,j,ia,ax,jh,pa⟩,?_⟩
    rintro q ⟨B,η,k,ib,be,kh,qa⟩
    obtain rfl := fn.1.2 i A B ia ib
    obtain rfl := (fn0_function_l K rw.2.2.1).1.2 _ _ _ ax be
    obtain rfl := (wadge_address_eq Z ok fn jh kh).mp rfl
    exact kpair_unique_l M Z.1 pa qa
  refine ⟨P,V,hP,vf,?_⟩
  intro i j A B p q ia jb ip jq
  obtain ⟨_,A',ξ,l,ia',ax,al,pl⟩ := (read i p).mp ip
  obtain ⟨_,B',η,k,jb',bx,bk,qk⟩ := (read j q).mp jq
  obtain rfl := fn.1.2 _ _ _ ia ia'
  obtain rfl := fn.1.2 _ _ _ jb jb'
  constructor
  · rintro rfl
    obtain ⟨rfl,rfl⟩ := I.injective pl qk
    exact (wadge_address_eq Z ok fn al bk).mpr rfl
  · rintro rfl
    obtain rfl := (fn0_function_l K rw.2.2.1).1.2 _ _ _ ax bx
    obtain rfl := (wadge_address_eq Z ok fn al bk).mp rfl
    exact kpair_unique_l M Z.1 pl qk

#print axioms wellordered_real_set_addresses
end UltimateL.Intro.RankMarker.SteelCaseTwo
