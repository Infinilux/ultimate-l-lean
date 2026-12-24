import UBScaleComparisonTower
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
set_predicate ScaleFields / scaleFields_m (a L Y F S n f g) in M :=
  ⟪∃ u v t p q, kpair0_sat_l(a,L,u) ∧ kpair0_sat_l(u,Y,v) ∧
    kpair0_sat_l(v,F,t) ∧ kpair0_sat_l(t,S,p) ∧ kpair0_sat_l(p,n,q) ∧ kpair0_sat_l(q,f,g)⟫
set_predicate ScaleDecode / scaleDecode_m (w f g r x y) in M :=
  ⟪Fn0_d(w,w,r) ∧ Fn0_d(w,w,x) ∧ Fn0_d(w,w,y) ∧
    ∀ i ∈ w, ∀ z ∈ w, ∀ a ∈ w, ∀ b ∈ w,
      rd_entry0_sat_l(i,z,r) → rd_entry0_sat_l(z,a,f) → rd_entry0_sat_l(z,b,g) →
      rd_entry0_sat_l(i,a,x) ∧ rd_entry0_sat_l(i,b,y)⟫
theorem scaleDecode_delta {d} (w f g r x y : Term d) : (scaleDecode_m w f g r x y).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))))
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_predicate PackedComparison / packedComparison_m (w a r) in M using Z, Z.1 :=
  ⟪∃ L Y F S n f g x y, ScaleFields(a,L,Y,F,S,n,f,g) ∧ ScaleDecode(w,f,g,r,x,y) ∧
    ScaleComparison(w,L,Y,F,S,n,x,y)⟫
include Z in
theorem scale_fields_exists (L Y F S n f g : M.Domain) :
    ∃ a, ScaleFields a L Y F S n f g := by
  obtain ⟨q,hq⟩ := I.total f g
  obtain ⟨p,hp⟩ := I.total n q
  obtain ⟨t,ht⟩ := I.total S p
  obtain ⟨v,hv⟩ := I.total F t
  obtain ⟨u,hu⟩ := I.total Y v
  obtain ⟨a,ha⟩ := I.total L u
  exact ⟨a,u,v,t,p,q,ha,hu,hv,ht,hp,hq⟩
theorem scale_fields_unique {a L Y F S n f g L' Y' F' S' n' f' g' : M.Domain}
    (fields₁ : ScaleFields a L Y F S n f g) (fields₂ : ScaleFields a L' Y' F' S' n' f' g') :
    L=L' ∧ Y=Y' ∧ F=F' ∧ S=S' ∧ n=n' ∧ f=f' ∧ g=g' := by
  obtain ⟨u,v,t,p,q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fields₁
  obtain ⟨u',v',t',p',q',k₁,k₂,k₃,k₄,k₅,k₆⟩ := fields₂
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₁ k₁
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₂ k₂
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₃ k₃
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₄ k₄
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₅ k₅
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₆ k₆
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
include Z in
theorem scale_decode_exists {w f g r : M.Domain}
    (ff : Fn0_d w w f) (gf : Fn0_d w w g) (rf : Fn0_d w w r) :
    ∃ x y, ScaleDecode w f g r x y := by
  let K := ZF.modelsKP Z
  obtain ⟨x,xf,xr⟩ := ZF.fseq_compose_l I Z (fn0_function_l K ff) (fn0_function_l K rf)
  obtain ⟨y,yf,yr⟩ := ZF.fseq_compose_l I Z (fn0_function_l K gf) (fn0_function_l K rf)
  exact ⟨x,y,rf,fn0_of_function_l K xf,fn0_of_function_l K yf,
    fun i _ z _ a _ b _ iz za zb => ⟨(xr.2 i a).mpr ⟨z,iz,za⟩,(yr.2 i b).mpr ⟨z,iz,zb⟩⟩⟩
include Z in
theorem scale_decode_unique {w f g r x y x' y' : M.Domain}
    (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    (p : ScaleDecode w f g r x y) (q : ScaleDecode w f g r x' y') :
    x=x' ∧ y=y' := by
  have digit i (iw : M.mem i w) : (∃ a, Rd_entry_d i a x ∧ Rd_entry_d i a x') ∧
      (∃ b, Rd_entry_d i b y ∧ Rd_entry_d i b y') := by
    obtain ⟨z,zw,iz⟩ := p.1.2.1 i iw
    obtain ⟨a,aΛ,za⟩ := ff.2.1 z zw
    obtain ⟨b,bΛ,zb⟩ := gf.2.1 z zw
    have l := p.2.2.2 i iw z zw a aΛ b bΛ iz za zb
    have rr := q.2.2.2 i iw z zw a aΛ b bΛ iz za zb
    exact ⟨⟨a,l.1,rr.1⟩,⟨b,l.2,rr.2⟩⟩
  exact ⟨p.2.1.ext_l Z.1 q.2.1 (fun i iw=>(digit i iw).1),
    p.2.2.1.ext_l Z.1 q.2.2.1 (fun i iw=>(digit i iw).2)⟩
include Z in
theorem packed_comparison_read {w a L Y F S n f g r x y : M.Domain}
    (fields : ScaleFields a L Y F S n f g) (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    (dec : ScaleDecode w f g r x y) :
    PackedComparison Z w a r ↔ ScaleComparison Z w L Y F S n x y := by
  constructor
  · rintro ⟨L',Y',F',S',n',f',g',x',y',fields',dec',comp⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := scale_fields_unique fields fields'
    obtain ⟨rfl,rfl⟩ := scale_decode_unique Z ff gf dec dec'
    exact comp
  · exact fun h=>⟨L,Y,F,S,n,f,g,x,y,fields,dec,h⟩
variable {N : Structure.{u}} (W : N.Models ZF) (e : CheckedMap M N)
theorem scale_fields_checked {a L Y F S n f g : M.Domain}
    (fields : ScaleFields a L Y F S n f g) :
    ScaleFields (e.map a) (e.map L) (e.map Y) (e.map F) (e.map S) (e.map n) (e.map f) (e.map g) := by
  obtain ⟨u,v,t,p,q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fields
  exact ⟨e.map u,e.map v,e.map t,e.map p,e.map q,
    image_kpair_l e.map e.full h₁,image_kpair_l e.map e.full h₂,image_kpair_l e.map e.full h₃,
    image_kpair_l e.map e.full h₄,image_kpair_l e.map e.full h₅,image_kpair_l e.map e.full h₆⟩
include Z W in
theorem scale_decode_checked {w f g r x y : M.Domain}
    (dec : ScaleDecode w f g r x y) :
    ScaleDecode (e.map w) (e.map f) (e.map g) (e.map r) (e.map x) (e.map y) := by
  let ρ : Env M 6 := ⟨fun i=>[w,f,g,r,x,y].get i,fun _=>w⟩
  exact (scaleDecode_sat_l W.1 (image_env_l e.map ρ) ..).mp
    ((delta0_image_l e.map e.inj e.full (scaleDecode_delta (.bound (0:Fin 6)) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ).mp
      ((scaleDecode_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr dec))
noncomputable def packed_query : Formula 1 3 := packedComparison_m (.bound 0) (.bound 1) (.bound 2)
theorem packed_query_closed : packed_query.FreeClosed := packedComparison_m_freeClosed _ _ _ rfl rfl rfl
include Z in
theorem packed_query_truth (w a r : M.Domain) :
    Formula.satisfies (⟨fun i=>[w,a,r].get i,fun _=>w⟩ : Env M 3) packed_query ↔ PackedComparison Z w a r :=
  packedComparison_sat_l Z ⟨fun i=>[w,a,r].get i,fun _=>w⟩ (.bound 0) (.bound 1) (.bound 2)
#print axioms scale_fields_exists
#print axioms scale_decode_exists
#print axioms packed_comparison_read
#print axioms scale_decode_checked
#print axioms packed_query_truth
end UltimateL.HODSeat.UBScaleSource
