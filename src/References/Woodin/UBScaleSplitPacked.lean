import UBScalePackedAbsolute
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
/-- Actual restriction along a natural-index function, independently
of the paired digits. For the two standard even/odd clocks this is
the existing GhReadPart predicate literally. -/
set_predicate SplitRead / splitRead_m (w E r x) in M :=
  ⟪∀ i ∈ w, ∀ v ∈ w, rd_entry0_sat_l(i,v,x) ↔
    ∃ j ∈ w, rd_entry0_sat_l(i,j,E) ∧ rd_entry0_sat_l(j,v,r)⟫
theorem splitRead_delta {n} (w E r x : Term n) : (splitRead_m w E r x).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))
set_predicate SplitDecode / splitDecode_m (w f g r x y) in M :=
  ⟪Fn0_d(w,w,r) ∧ Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧ SplitRead(w,f,r,x) ∧ SplitRead(w,g,r,y)⟫
theorem splitDecode_delta {d} (w f g r x y : Term d) : (splitDecode_m w f g r x y).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (splitRead_delta ..) (splitRead_delta ..))))
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_predicate SplitPackedComparison / splitPackedComparison_m (w a r) in M using Z, Z.1 :=
  ⟪∃ L Y F S n f g x y, ScaleFields(a,L,Y,F,S,n,f,g) ∧ SplitDecode(w,f,g,r,x,y) ∧
    ScaleComparison(w,L,Y,F,S,n,x,y)⟫
include Z in
theorem split_decode_exists {w f g r : M.Domain}
    (ff : Fn0_d w w f) (gf : Fn0_d w w g) (rf : Fn0_d w w r) :
    ∃ x y, SplitDecode w f g r x y := by
  let K := ZF.modelsKP Z
  obtain ⟨x,xf,xr⟩ := ZF.fseq_compose_l I Z (fn0_function_l K rf) (fn0_function_l K ff)
  obtain ⟨y,yf,yr⟩ := ZF.fseq_compose_l I Z (fn0_function_l K rf) (fn0_function_l K gf)
  refine ⟨x,y,rf,fn0_of_function_l K xf,fn0_of_function_l K yf,?_ ,?_⟩
  · intro i _ v _
    exact (xr.2 i v).trans ⟨fun ⟨j,ij,jv⟩=>⟨j,(ff.bound_l ij).2,ij,jv⟩,fun ⟨j,_,ij,jv⟩=>⟨j,ij,jv⟩⟩
  · intro i _ v _
    exact (yr.2 i v).trans ⟨fun ⟨j,ij,jv⟩=>⟨j,(gf.bound_l ij).2,ij,jv⟩,fun ⟨j,_,ij,jv⟩=>⟨j,ij,jv⟩⟩
include Z in
theorem split_decode_unique {w f g r x y x' y' : M.Domain}
    (_ff : Fn0_d w w f) (_gf : Fn0_d w w g)
    (p : SplitDecode w f g r x y) (q : SplitDecode w f g r x' y') :
    x=x' ∧ y=y' := by
  refine ⟨p.2.1.ext_l Z.1 q.2.1 (fun i iw=>?_),
    p.2.2.1.ext_l Z.1 q.2.2.1 (fun i iw=>?_)⟩
  · obtain ⟨v,vw,iv⟩ := p.2.1.2.1 i iw
    exact ⟨v,iv,(q.2.2.2.1 i iw v vw).mpr ((p.2.2.2.1 i iw v vw).mp iv)⟩
  · obtain ⟨v,vw,iv⟩ := p.2.2.1.2.1 i iw
    exact ⟨v,iv,(q.2.2.2.2 i iw v vw).mpr ((p.2.2.2.2 i iw v vw).mp iv)⟩
include Z in
theorem split_packed_comparison_read {w a L Y F S n f g r x y : M.Domain}
    (fields : ScaleFields a L Y F S n f g) (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    (dec : SplitDecode w f g r x y) :
    SplitPackedComparison Z w a r ↔ ScaleComparison Z w L Y F S n x y := by
  constructor
  · rintro ⟨L',Y',F',S',n',f',g',x',y',fields',dec',comp⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := scale_fields_unique fields fields'
    obtain ⟨rfl,rfl⟩ := split_decode_unique Z ff gf dec dec'
    exact comp
  · exact fun h=>⟨L,Y,F,S,n,f,g,x,y,fields,dec,h⟩
variable {N : Structure.{u}} (W : N.Models ZF) (e : CheckedMap M N)
include Z W in
theorem split_decode_checked {w f g r x y : M.Domain}
    (dec : SplitDecode w f g r x y) :
    SplitDecode (e.map w) (e.map f) (e.map g) (e.map r) (e.map x) (e.map y) := by
  let ρ : Env M 6 := ⟨fun i=>[w,f,g,r,x,y].get i,fun _=>w⟩
  exact (splitDecode_sat_l W.1 (image_env_l e.map ρ) ..).mp
    ((delta0_image_l e.map e.inj e.full (splitDecode_delta (.bound (0:Fin 6)) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ).mp
      ((splitDecode_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr dec))
noncomputable def split_packed_query : Formula 1 3 := splitPackedComparison_m (.bound 0) (.bound 1) (.bound 2)
theorem split_packed_query_closed : split_packed_query.FreeClosed := splitPackedComparison_m_freeClosed _ _ _ rfl rfl rfl
include Z in
theorem split_packed_query_truth (w a r : M.Domain) :
    Formula.satisfies (⟨fun i=>[w,a,r].get i,fun _=>w⟩ : Env M 3) split_packed_query ↔ SplitPackedComparison Z w a r :=
  splitPackedComparison_sat_l Z ⟨fun i=>[w,a,r].get i,fun _=>w⟩ (.bound 0) (.bound 1) (.bound 2)
#print axioms split_decode_exists
#print axioms split_packed_comparison_read
#print axioms split_decode_checked
end UltimateL.HODSeat.UBScaleSource
